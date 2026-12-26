/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.BoundaryRetraction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Massey.CornerClass
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SplittingTorsor.ExplicitDelta1
import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Central.Defect
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# The twisted boundary sequence and refined lifting modulo `P_(r,s)`

Let `Γ` be a topological group, `R` a discrete commutative ring with trivial `Γ`-action, `r, s : ℕ`
with `r + s < n`, `U = Uₙ₊₁(R)`, `Z` its centre (the corner subgroup), and `P = P_(r,s)` the
two-boundary subgroup. Given a continuous homomorphism `β : Γ → U/Z`, conjugation by any lift of
`β g` to `U` acts on the abelian normal subgroup `P` and trivially on its central subgroup `Z`,
making

```text
0 → R → P → P/Z → 0
```

an additively split short exact sequence of discrete `Γ`-modules
(`TauCeti.ContCohomology.twoBoundaryShortExact`). Its splitting class lives in
`H¹(Γ, Hom_pt(P/Z, R))`, and for finite `R` in `H¹(Γ, InternalHom Γ (P/Z) R)`.

This file proves the cohomological lifting criteria of Harpaz and Wittenberg's proof of refined
lifting:

* If the pulled-back corner extension class `β*u ∈ H²(Γ, R)` vanishes, then `β` lifts directly to
  a continuous homomorphism `Γ → U`
  (`TauCeti.ContCohomology.exists_lift_of_pullbackCornerExtensionClass_eq_zero`).
* If `-β*u` lies in the image of the connecting map `δ¹ : H¹(Γ, P/Z) → H²(Γ, R)`, then `β` agrees
  modulo `P` with a continuous homomorphism `Γ → U`
  (`TauCeti.ContCohomology.exists_twoBoundary_lift_of_neg_pullbackCornerExtensionClass_mem_range`).
* Over `R = ℤ/m` with `r + s + 1 = n`, if the splitting class vanishes, then `β` admits an
  equivariant boundary retraction, lands in the image of its stabilizer, and lifts directly to `U`
  (`TauCeti.ContCohomology.exists_lift_of_explicitSplittingClass_eq_zero`).
* Combining the split and nonsplit cases, over `R = 𝔽_p` (`p` prime) with `r + s + 1 = n`, if
  Tate's degree-one duality map `dualityMap1 Γ (P/Z) N` is surjective for a discrete `Γ`-module
  `N` equivariantly isomorphic to `𝔽_p`, then `β` always agrees modulo `P` with a continuous
  homomorphism `Γ → U`
  (`TauCeti.ContCohomology.exists_twoBoundary_lift_of_surjective_dualityMap1`).

## Main definitions

* `TauCeti.ContCohomology.TwoBoundaryModule` and
  `TauCeti.ContCohomology.TwoBoundaryQuotientModule`: `P` and `P/Z` with their conjugation
  `Γ`-actions induced by `β`.
* `TauCeti.ContCohomology.twoBoundaryShortExact` and
  `TauCeti.ContCohomology.twoBoundaryAddSection`: the twisted boundary short exact sequence and
  its canonical additive section.

## Main statements

* `TauCeti.ContCohomology.exists_lift_of_pullbackCornerExtensionClass_eq_zero`
* `TauCeti.ContCohomology.exists_lift_of_explicitSplittingClass_eq_zero`
* `TauCeti.ContCohomology.exists_twoBoundary_lift_of_neg_pullbackCornerExtensionClass_mem_range`
* `TauCeti.ContCohomology.exists_twoBoundary_lift_of_surjective_dualityMap1`

## References

* Y. Harpaz and O. Wittenberg, *The Massey vanishing conjecture for number fields*, Duke Math. J.
  172 (2023), §5, Proposition 5.3 and Lemma 5.5.
-/

public section

namespace TauCeti.ContCohomology

open UpperUnitriangularGroup Matrix

/-! ### Direct lifting when the corner class vanishes -/

section DirectLift

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {R : Type} [Ring R] [TopologicalSpace R] [DiscreteTopology R]
  [DistribMulAction Γ R] [ContinuousSMul Γ R] {n : ℕ} [NeZero n]

omit [Ring R] [DistribMulAction Γ R] [ContinuousSMul Γ R] in
/-- A homomorphism `ρ : Γ →* U` whose values depend continuously on `a : Γ → R` (with `R` discrete)
and are constant on an open neighbourhood `s` of `1` once `a g = a 1` has open kernel. -/
private theorem isOpen_ker_of_central_mul {U : Type*} [Group U] (ρ : Γ →* U) {a : Γ → R}
    (ha : Continuous a) {s : Set Γ} (hs : IsOpen s) (hs1 : (1 : Γ) ∈ s)
    (hconst : ∀ g ∈ s, a g = a 1 → ρ g = ρ 1) : IsOpen (ρ.ker : Set Γ) :=
  Subgroup.isOpen_of_mem_nhds ρ.ker (Filter.mem_of_superset
    (((ha.isOpen_preimage {a 1} (isOpen_discrete _)).inter hs).mem_nhds ⟨rfl, hs1⟩)
    fun g ⟨hag, hgs⟩ ↦ (hconst g hgs hag).trans ρ.map_one)

/-- Turn a vanishing central obstruction `H2pi Γ R f = 0` for `b : Γ → Uₙ₊₁(R)` into a
multiplicative central correction `g ↦ cornerHom (ofAdd (a g)) * b g` with continuous `a : Γ → R`,
via `TauCeti.NonabelianH1.H2pi_eq_zero_iff_exists_central_mul_isCocycle`. -/
private theorem exists_central_mul_hom_of_H2pi_eq_zero (htriv : ∀ (g : Γ) (r : R), g • r = r)
    {b : Γ → upperUnitriangularGroup (Fin (n + 1)) R} {f : Z2 Γ R}
    (hf : ∀ g h : Γ,
      cornerHom (Multiplicative.ofAdd (f.val (g, h))) = b g * b h * (b (g * h))⁻¹)
    (h0 : H2pi Γ R f = 0) :
    ∃ (a : Γ → R) (ρ' : Γ →* upperUnitriangularGroup (Fin (n + 1)) R),
      Continuous a ∧ ∀ g : Γ, ρ' g = cornerHom (Multiplicative.ofAdd (a g)) * b g := by
  let _ : MulDistribMulAction Γ (upperUnitriangularGroup (Fin (n + 1)) R) :=
    MulDistribMulAction.compHom (upperUnitriangularGroup (Fin (n + 1)) R)
      (1 : Γ →* MulAut (upperUnitriangularGroup (Fin (n + 1)) R))
  have htrivU (g : Γ) (u : upperUnitriangularGroup (Fin (n + 1)) R) : g • u = u := rfl
  have hequiv : ∀ (g : Γ) (m : Multiplicative R),
      cornerHom (n := n) (g • m) = g • cornerHom (n := n) m := fun g m ↦ by
    have hsm : g • m = m := Multiplicative.toAdd.injective (htriv g m.toAdd)
    rw [hsm, htrivU]
  have hcent : (cornerHom (R := R) (n := n)).range ≤
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R) := by
    rintro _ ⟨t, rfl⟩; exact cornerHom_mem_center t
  obtain ⟨a, ha_cont, hmul⟩ :=
    (NonabelianH1.H2pi_eq_zero_iff_exists_central_mul_isCocycle (G := Γ) (M := R)
      (B := upperUnitriangularGroup (Fin (n + 1)) R) (i := cornerHom (R := R) (n := n))
      cornerHom_injective hequiv hcent (b := b)
      (fun ⟨g, h⟩ ↦ by rw [NonabelianH1.defect_apply, htrivU]; exact hf g h)).1 h0
  exact ⟨a, MonoidHom.mk' (fun g ↦ cornerHom (Multiplicative.ofAdd (a g)) * b g)
    (fun g h ↦ by simpa only [htrivU] using hmul g h), ha_cont, fun _ ↦ rfl⟩

/-- **A homomorphism to `U/Z` with vanishing corner class lifts to `U`.** If `β*u = 0` in
`H²(Γ, R)` (trivial action), then a continuous central correction turns the corner-zero section
`cornerSection ∘ β` into a continuous homomorphism `ρ' : Γ → U` lifting `β`. -/
theorem exists_lift_of_pullbackCornerExtensionClass_eq_zero
    (htriv : ∀ (g : Γ) (r : R), g • r = r)
    (β : Γ →* upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R))
    (hβ : IsOpen (β.ker : Set Γ))
    (h0 : pullbackCornerExtensionClass htriv β hβ = 0) :
    ∃ ρ' : Γ →* upperUnitriangularGroup (Fin (n + 1)) R,
      IsOpen (ρ'.ker : Set Γ) ∧ (QuotientGroup.mk' _).comp ρ' = β := by
  rw [pullbackCornerExtensionClass_eq_H2pi] at h0
  have hdef (g h : Γ) :
      cornerHom (Multiplicative.ofAdd (cornerFactorSet (β g, β h)).toAdd) =
        cornerSection (β g) * cornerSection (β h) * (cornerSection (β (g * h)))⁻¹ := by
    rw [ofAdd_toAdd, cornerSection_mul_cornerSection, ← β.map_mul, ← cornerFactorSet_apply,
      Subgroup.mem_center_iff.1 (cornerHom_mem_center _) (cornerSection (β (g * h))),
      mul_inv_cancel_right]
  obtain ⟨a, ρ', ha_cont, hρ'⟩ := exists_central_mul_hom_of_H2pi_eq_zero htriv hdef h0
  have hρ'open : IsOpen (ρ'.ker : Set Γ) :=
    isOpen_ker_of_central_mul ρ' ha_cont hβ (one_mem _) fun g hg hag ↦ by
      rw [hρ' g, hρ' 1, hag, MonoidHom.mem_ker.1 hg, β.map_one]
  refine ⟨ρ', hρ'open, MonoidHom.ext fun g ↦ ?_⟩
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, hρ']
  rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (cornerHom_mem_center _), one_mul,
    mk_cornerSection]

end DirectLift

/-! ### The twisted boundary modules -/

section TwistedModules

variable {Γ : Type*} [Group Γ] {R : Type*} [Ring R] {n r s : ℕ}

/-- The two-boundary subgroup `P_(r,s)` with `r + s < n`, written additively and carrying the
conjugation action of `Γ` through a homomorphism `β : Γ → Uₙ₊₁(R)/Z`. -/
@[expose] def TwoBoundaryModule (_hrs : r + s < n)
    (_β : Γ →* upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) : Type _ :=
  Additive (twoBoundarySubgroup (R := R) n r s)

/-- The quotient `P_(r,s)/Z` with `r + s < n`, written additively and carrying the conjugation
action of `Γ` through a homomorphism `β : Γ → Uₙ₊₁(R)/Z`. -/
@[expose] def TwoBoundaryQuotientModule (_hrs : r + s < n)
    (_β : Γ →* upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) : Type _ :=
  Additive (twoBoundarySubgroup (R := R) n r s ⧸
    (superdiagonalSubgroup (n := n + 1) n).subgroupOf (twoBoundarySubgroup n r s))

variable (hrs : r + s < n)
  (β : Γ →* upperUnitriangularGroup (Fin (n + 1)) R ⧸
    Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R))

/-- The underlying element of `P_(r,s)` of a term in `TwoBoundaryModule`. -/
@[expose] def TwoBoundaryModule.toSubgroup (x : TwoBoundaryModule hrs β) :
    twoBoundarySubgroup (R := R) n r s :=
  Additive.toMul x

/-- View an element of `P_(r,s)` in `TwoBoundaryModule`. -/
@[expose] def TwoBoundaryModule.ofSubgroup (x : twoBoundarySubgroup (R := R) n r s) :
    TwoBoundaryModule hrs β :=
  Additive.ofMul x

/-- The underlying element of `P_(r,s)/Z` of a term in `TwoBoundaryQuotientModule`. -/
@[expose] def TwoBoundaryQuotientModule.toQuotient (x : TwoBoundaryQuotientModule hrs β) :
    twoBoundarySubgroup (R := R) n r s ⧸
      (superdiagonalSubgroup (n := n + 1) n).subgroupOf (twoBoundarySubgroup n r s) :=
  Additive.toMul x

/-- View an element of `P_(r,s)/Z` in `TwoBoundaryQuotientModule`. -/
@[expose] def TwoBoundaryQuotientModule.ofQuotient
    (x : twoBoundarySubgroup (R := R) n r s ⧸
      (superdiagonalSubgroup (n := n + 1) n).subgroupOf (twoBoundarySubgroup n r s)) :
    TwoBoundaryQuotientModule hrs β :=
  Additive.ofMul x

@[simp]
theorem TwoBoundaryModule.toSubgroup_ofSubgroup (x : twoBoundarySubgroup (R := R) n r s) :
    (TwoBoundaryModule.ofSubgroup hrs β x).toSubgroup = x := rfl

@[simp]
theorem TwoBoundaryModule.ofSubgroup_toSubgroup (x : TwoBoundaryModule hrs β) :
    TwoBoundaryModule.ofSubgroup hrs β x.toSubgroup = x := rfl

@[simp]
theorem TwoBoundaryQuotientModule.toQuotient_ofQuotient
    (x : twoBoundarySubgroup (R := R) n r s ⧸
      (superdiagonalSubgroup (n := n + 1) n).subgroupOf (twoBoundarySubgroup n r s)) :
    (TwoBoundaryQuotientModule.ofQuotient hrs β x).toQuotient = x := rfl

@[simp]
theorem TwoBoundaryQuotientModule.ofQuotient_toQuotient (x : TwoBoundaryQuotientModule hrs β) :
    TwoBoundaryQuotientModule.ofQuotient hrs β x.toQuotient = x := rfl

instance : AddCommGroup (TwoBoundaryModule hrs β) :=
  letI : CommGroup (twoBoundarySubgroup (R := R) n r s) :=
    { (inferInstance : Group (twoBoundarySubgroup (R := R) n r s)) with
      mul_comm := (isMulCommutative_twoBoundarySubgroup (R := R) hrs).is_comm.comm }
  inferInstanceAs (AddCommGroup (Additive (twoBoundarySubgroup (R := R) n r s)))

instance : TopologicalSpace (TwoBoundaryModule hrs β) := ⊥

instance : DiscreteTopology (TwoBoundaryModule hrs β) := ⟨rfl⟩

instance : AddCommGroup (TwoBoundaryQuotientModule hrs β) :=
  letI : CommGroup (twoBoundarySubgroup (R := R) n r s) :=
    { (inferInstance : Group (twoBoundarySubgroup (R := R) n r s)) with
      mul_comm := (isMulCommutative_twoBoundarySubgroup (R := R) hrs).is_comm.comm }
  inferInstanceAs (AddCommGroup (Additive (twoBoundarySubgroup (R := R) n r s ⧸
    (superdiagonalSubgroup (n := n + 1) n).subgroupOf (twoBoundarySubgroup n r s))))

instance : TopologicalSpace (TwoBoundaryQuotientModule hrs β) := ⊥

instance : DiscreteTopology (TwoBoundaryQuotientModule hrs β) := ⟨rfl⟩

instance [Finite R] : Finite (TwoBoundaryModule hrs β) :=
  Finite.of_equiv _ ((twoBoundaryEquiv (R := R) hrs).symm.toEquiv.trans Multiplicative.toAdd)

instance [Finite R] : Finite (TwoBoundaryQuotientModule hrs β) :=
  Finite.of_equiv _
    ((twoBoundaryQuotientEquiv (R := R) (by omega) (by omega)).symm.toEquiv.trans
      Multiplicative.toAdd)

/-- Conjugation of `P_(r,s)` by `Uₙ₊₁(R)` descends to `Uₙ₊₁(R)/Z`, because central elements act
trivially. -/
noncomputable def twoBoundaryConjHom :
    (upperUnitriangularGroup (Fin (n + 1)) R ⧸
        Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) →*
      MulAut (twoBoundarySubgroup (R := R) n r s) :=
  QuotientGroup.lift (Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R))
    (MulAut.conjNormal (H := twoBoundarySubgroup (R := R) n r s)) fun u hu ↦
    MulEquiv.ext fun x ↦ Subtype.ext <| by
      change u * x.val * u⁻¹ = x.val
      rw [← Subgroup.mem_center_iff.1 hu x.val, mul_inv_cancel_right]

private theorem twoBoundaryConjHom_mk (u : upperUnitriangularGroup (Fin (n + 1)) R) :
    twoBoundaryConjHom (R := R) (n := n) (r := r) (s := s) (QuotientGroup.mk u) =
      MulAut.conjNormal u :=
  rfl

private theorem twoBoundaryConjHom_preserves_corner
    (q : upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R))
    (x : twoBoundarySubgroup (R := R) n r s)
    (hx : x ∈ (superdiagonalSubgroup (n := n + 1) n).subgroupOf (twoBoundarySubgroup n r s)) :
    twoBoundaryConjHom (R := R) (n := n) (r := r) (s := s) q x ∈
      (superdiagonalSubgroup (n := n + 1) n).subgroupOf (twoBoundarySubgroup n r s) := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  rw [twoBoundaryConjHom_mk, Subgroup.mem_subgroupOf]
  change u * x.val * u⁻¹ ∈ superdiagonalSubgroup (n := n + 1) n
  have hz : (x : upperUnitriangularGroup (Fin (n + 1)) R) ∈
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R) :=
    center_eq_superdiagonalSubgroup (R := R) (n := n) ▸ hx
  rw [Subgroup.mem_center_iff.1 hz u, mul_inv_cancel_right]
  exact hx

/-- `Γ` acts on `TwoBoundaryModule` by conjugation through `β`. -/
noncomputable instance : DistribMulAction Γ (TwoBoundaryModule hrs β) :=
  letI : MulDistribMulAction Γ (twoBoundarySubgroup (R := R) n r s) :=
    MulDistribMulAction.compHom (twoBoundarySubgroup (R := R) n r s)
      ((twoBoundaryConjHom (R := R) (n := n) (r := r) (s := s)).comp β)
  inferInstanceAs (DistribMulAction Γ (Additive (twoBoundarySubgroup (R := R) n r s)))

/-- Conjugation by any lift `u` of `β g` computes the `Γ`-action on `TwoBoundaryModule`. -/
theorem coe_smul_twoBoundaryModule_of_mk (g : Γ) (x : TwoBoundaryModule hrs β)
    {u : upperUnitriangularGroup (Fin (n + 1)) R}
    (hu : (QuotientGroup.mk u : upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) = β g) :
    ((g • x).toSubgroup.val : upperUnitriangularGroup (Fin (n + 1)) R) =
      u * x.toSubgroup.val * u⁻¹ := by
  change (twoBoundaryConjHom (R := R) (n := n) (r := r) (s := s) (β g) x.toSubgroup).val =
    u * x.toSubgroup.val * u⁻¹
  rw [← hu, twoBoundaryConjHom_mk]
  rfl

/-- Conjugation by `Uₙ₊₁(R)/Z` descends to automorphisms of `P_(r,s)/Z`. -/
noncomputable def twoBoundaryQuotientConjHom :
    (upperUnitriangularGroup (Fin (n + 1)) R ⧸
        Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) →*
      MulAut (twoBoundarySubgroup (R := R) n r s ⧸
        (superdiagonalSubgroup (n := n + 1) n).subgroupOf (twoBoundarySubgroup n r s)) where
  toFun q :=
    { toFun := QuotientGroup.map
        ((superdiagonalSubgroup (n := n + 1) n).subgroupOf (twoBoundarySubgroup (R := R) n r s))
        ((superdiagonalSubgroup (n := n + 1) n).subgroupOf (twoBoundarySubgroup (R := R) n r s))
        (twoBoundaryConjHom (R := R) (n := n) (r := r) (s := s) q).toMonoidHom
        (fun y hy ↦ twoBoundaryConjHom_preserves_corner (R := R) (n := n) (r := r) (s := s) q y hy)
      invFun := QuotientGroup.map
        ((superdiagonalSubgroup (n := n + 1) n).subgroupOf (twoBoundarySubgroup (R := R) n r s))
        ((superdiagonalSubgroup (n := n + 1) n).subgroupOf (twoBoundarySubgroup (R := R) n r s))
        (twoBoundaryConjHom (R := R) (n := n) (r := r) (s := s) q⁻¹).toMonoidHom
        (fun y hy ↦ twoBoundaryConjHom_preserves_corner (R := R) (n := n) (r := r) (s := s)
          q⁻¹ y hy)
      left_inv := fun x ↦ by
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
        change QuotientGroup.mk (twoBoundaryConjHom (R := R) (n := n) (r := r) (s := s) q⁻¹
          (twoBoundaryConjHom (R := R) (n := n) (r := r) (s := s) q y)) = _
        rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
      right_inv := fun x ↦ by
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
        change QuotientGroup.mk (twoBoundaryConjHom (R := R) (n := n) (r := r) (s := s) q
          (twoBoundaryConjHom (R := R) (n := n) (r := r) (s := s) q⁻¹ y)) = _
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
      map_mul' := map_mul _ }
  map_one' := MulEquiv.ext fun x ↦ by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    change QuotientGroup.mk (twoBoundaryConjHom (R := R) (n := n) (r := r) (s := s) 1 y) =
      QuotientGroup.mk y
    rw [map_one, MulAut.one_apply]
  map_mul' q₁ q₂ := MulEquiv.ext fun x ↦ by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    change QuotientGroup.mk (twoBoundaryConjHom (R := R) (n := n) (r := r) (s := s) (q₁ * q₂) y) =
      QuotientGroup.mk (twoBoundaryConjHom (R := R) (n := n) (r := r) (s := s) q₁
        (twoBoundaryConjHom (R := R) (n := n) (r := r) (s := s) q₂ y))
    rw [map_mul, MulAut.mul_apply]

/-- `Γ` acts on `TwoBoundaryQuotientModule` by the induced conjugation action through `β`. -/
noncomputable instance : DistribMulAction Γ (TwoBoundaryQuotientModule hrs β) :=
  letI : MulDistribMulAction Γ (twoBoundarySubgroup (R := R) n r s ⧸
      (superdiagonalSubgroup (n := n + 1) n).subgroupOf (twoBoundarySubgroup n r s)) :=
    MulDistribMulAction.compHom _
      ((twoBoundaryQuotientConjHom (R := R) (n := n) (r := r) (s := s)).comp β)
  inferInstanceAs (DistribMulAction Γ (Additive (twoBoundarySubgroup (R := R) n r s ⧸
    (superdiagonalSubgroup (n := n + 1) n).subgroupOf (twoBoundarySubgroup n r s))))

/-- The action on `TwoBoundaryQuotientModule` is computed on representatives in
`TwoBoundaryModule`. -/
@[simp]
theorem smul_twoBoundaryQuotientModule_mk (g : Γ) (x : twoBoundarySubgroup (R := R) n r s) :
    g • TwoBoundaryQuotientModule.ofQuotient hrs β (QuotientGroup.mk x) =
      TwoBoundaryQuotientModule.ofQuotient hrs β
        (QuotientGroup.mk (g • TwoBoundaryModule.ofSubgroup hrs β x).toSubgroup) := by
  rfl

/-- If `m` kills `R`, then `m` kills `TwoBoundaryQuotientModule`. -/
theorem nsmul_twoBoundaryQuotientModule_eq_zero {m : ℕ} (hm : ∀ x : R, m • x = 0)
    (q : TwoBoundaryQuotientModule hrs β) : m • q = 0 := by
  have he := twoBoundaryQuotientEquiv (R := R) (n := n) (r := r) (s := s) (by omega) (by omega)
  apply Additive.toMul.injective
  apply he.injective
  have hpow : (m • q).toQuotient = q.toQuotient ^ m := rfl
  have hzero : (0 : TwoBoundaryQuotientModule hrs β).toQuotient = 1 := rfl
  change he (m • q).toQuotient = he (0 : TwoBoundaryQuotientModule hrs β).toQuotient
  rw [hpow, hzero, map_pow, map_one]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  exact Prod.ext (funext fun _ ↦ hm _) (funext fun _ ↦ hm _)

section ContinuousAction

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]

theorem continuousSMul_twoBoundaryModule (hβ : IsOpen (β.ker : Set Γ)) :
    ContinuousSMul Γ (TwoBoundaryModule hrs β) :=
  continuousSMul_iff_stabilizer_isOpen.2 fun x ↦ Subgroup.isOpen_mono (H₁ := β.ker)
    (fun g hg ↦ Additive.toMul.injective <| by
      change twoBoundaryConjHom (β g) x.toSubgroup = x.toSubgroup
      rw [MonoidHom.mem_ker.1 hg, map_one, MulAut.one_apply]) hβ

theorem continuousSMul_twoBoundaryQuotientModule (hβ : IsOpen (β.ker : Set Γ)) :
    ContinuousSMul Γ (TwoBoundaryQuotientModule hrs β) :=
  continuousSMul_iff_stabilizer_isOpen.2 fun x ↦ Subgroup.isOpen_mono (H₁ := β.ker)
    (fun g hg ↦ Additive.toMul.injective <| by
      change twoBoundaryQuotientConjHom (β g) x.toQuotient = x.toQuotient
      rw [MonoidHom.mem_ker.1 hg, map_one, MulAut.one_apply]) hβ

end ContinuousAction

/-! ### The twisted boundary short exact sequence -/

section Sequence

variable [TopologicalSpace R] [DiscreteTopology R] [NeZero n] [DistribMulAction Γ R]
  (htriv : ∀ (g : Γ) (t : R), g • t = t)

omit [TopologicalSpace R] [DiscreteTopology R] [DistribMulAction Γ R] in
private theorem twoBoundaryShortExact_exact (x : TwoBoundaryModule hrs β) :
    TwoBoundaryQuotientModule.ofQuotient hrs β (QuotientGroup.mk x.toSubgroup) = 0 ↔
      x ∈ Set.range (fun t : R ↦ TwoBoundaryModule.ofSubgroup hrs β
        ⟨cornerHom (Multiplicative.ofAdd t),
          superdiagonalSubgroup_le_twoBoundarySubgroup (R := R) (n := n) (r := r) (s := s)
            (center_eq_superdiagonalSubgroup (R := R) (n := n) ▸
              cornerHom_mem_center (Multiplicative.ofAdd t))⟩) := by
  constructor
  · intro hx
    have hx' : (QuotientGroup.mk x.toSubgroup :
        twoBoundarySubgroup (R := R) n r s ⧸
          (superdiagonalSubgroup (n := n + 1) n).subgroupOf (twoBoundarySubgroup n r s)) = 1 :=
      congrArg (TwoBoundaryQuotientModule.toQuotient hrs β) hx
    have hmem : x.toSubgroup.val ∈ Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R) := by
      rw [center_eq_superdiagonalSubgroup]; exact (QuotientGroup.eq_one_iff x.toSubgroup).1 hx'
    obtain ⟨t, ht⟩ := (range_cornerHom (R := R) (n := n)).symm ▸ hmem
    refine ⟨t.toAdd, Additive.toMul.injective (Subtype.ext ?_)⟩
    change cornerHom (Multiplicative.ofAdd t.toAdd) = x.toSubgroup.val
    rw [ofAdd_toAdd]; exact ht
  · rintro ⟨t, rfl⟩
    apply Additive.toMul.injective
    apply (QuotientGroup.eq_one_iff _).2
    rw [Subgroup.mem_subgroupOf]
    change cornerHom (Multiplicative.ofAdd t) ∈ superdiagonalSubgroup (n := n + 1) n
    rw [← center_eq_superdiagonalSubgroup]; exact cornerHom_mem_center _

/-- **The twisted boundary short exact sequence** `0 → R → P_(r,s) → P_(r,s)/Z → 0` of discrete
`Γ`-modules attached to `β : Γ → Uₙ₊₁(R)/Z`, for `r + s < n`. -/
noncomputable def twoBoundaryShortExact :
    DiscreteShortExact Γ R (TwoBoundaryModule hrs β) (TwoBoundaryQuotientModule hrs β) where
  incl :=
    { toFun := fun t ↦ TwoBoundaryModule.ofSubgroup hrs β
        ⟨cornerHom (Multiplicative.ofAdd t),
          superdiagonalSubgroup_le_twoBoundarySubgroup (R := R) (n := n) (r := r) (s := s)
            (center_eq_superdiagonalSubgroup (R := R) (n := n) ▸
              cornerHom_mem_center (Multiplicative.ofAdd t))⟩
      map_zero' := Additive.toMul.injective (Subtype.ext (by
        change cornerHom (Multiplicative.ofAdd (0 : R)) = 1; rw [ofAdd_zero, map_one]))
      map_add' := fun a b ↦ Additive.toMul.injective (Subtype.ext (by
        change cornerHom (Multiplicative.ofAdd (a + b)) =
          cornerHom (Multiplicative.ofAdd a) * cornerHom (Multiplicative.ofAdd b)
        rw [ofAdd_add, map_mul])) }
  proj :=
    { toFun := fun x ↦ TwoBoundaryQuotientModule.ofQuotient hrs β (QuotientGroup.mk x.toSubgroup)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  incl_equivariant := fun g t ↦ Additive.toMul.injective (Subtype.ext (by
    rw [htriv]
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (β g)
    have hsmul := coe_smul_twoBoundaryModule_of_mk hrs β g
      (TwoBoundaryModule.ofSubgroup hrs β ⟨cornerHom (Multiplicative.ofAdd t),
        superdiagonalSubgroup_le_twoBoundarySubgroup (R := R) (n := n) (r := r) (s := s)
          (center_eq_superdiagonalSubgroup (R := R) (n := n) ▸
            cornerHom_mem_center (Multiplicative.ofAdd t))⟩) hu
    change cornerHom (Multiplicative.ofAdd t) =
      (g • TwoBoundaryModule.ofSubgroup hrs β
        ⟨cornerHom (Multiplicative.ofAdd t), _⟩).toSubgroup.val
    rw [hsmul]
    change cornerHom (Multiplicative.ofAdd t) = u * cornerHom (Multiplicative.ofAdd t) * u⁻¹
    rw [Subgroup.mem_center_iff.1 (cornerHom_mem_center (Multiplicative.ofAdd t)) u,
      mul_inv_cancel_right]))
  proj_equivariant := fun _ _ ↦ rfl
  incl_injective := fun _ _ h ↦
    Multiplicative.ofAdd.injective (cornerHom_injective
      (congrArg (fun x : TwoBoundaryModule hrs β ↦ x.toSubgroup.val) h))
  proj_surjective := fun q ↦ by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective q.toQuotient
    exact ⟨TwoBoundaryModule.ofSubgroup hrs β x, Additive.toMul.injective hx⟩
  exact := twoBoundaryShortExact_exact hrs β

/-- The canonical additive section of `twoBoundaryShortExact`, given by setting the corner entry
to zero. -/
noncomputable def twoBoundaryAddSection : (twoBoundaryShortExact hrs β htriv).AddSection where
  toAddMonoidHom :=
    { toFun := fun q ↦ TwoBoundaryModule.ofSubgroup hrs β
        ((twoBoundaryEquiv hrs).symm (Multiplicative.ofAdd (0,
          (twoBoundaryQuotientEquiv (R := R) (by omega) (by omega) q.toQuotient).toAdd)))
      map_zero' := by
        apply Additive.toMul.injective
        change (twoBoundaryEquiv hrs).symm (Multiplicative.ofAdd (0,
          (twoBoundaryQuotientEquiv (R := R) (n := n) (r := r) (s := s) (by omega) (by omega)
            1).toAdd)) = 1
        have h0 : ((0 : R), (0 : (Fin s → R) × (Fin r → R))) =
            (0 : R × (Fin s → R) × (Fin r → R)) := rfl
        rw [map_one, toAdd_one, h0, ofAdd_zero, map_one]
      map_add' := fun q₁ q₂ ↦ by
        apply Additive.toMul.injective
        change (twoBoundaryEquiv hrs).symm (Multiplicative.ofAdd (0,
          (twoBoundaryQuotientEquiv (R := R) (n := n) (r := r) (s := s) (by omega) (by omega)
            (q₁.toQuotient * q₂.toQuotient)).toAdd)) =
          (twoBoundaryEquiv hrs).symm (Multiplicative.ofAdd (0,
            (twoBoundaryQuotientEquiv (R := R) (n := n) (r := r) (s := s) (by omega) (by omega)
              q₁.toQuotient).toAdd)) *
          (twoBoundaryEquiv hrs).symm (Multiplicative.ofAdd (0,
            (twoBoundaryQuotientEquiv (R := R) (n := n) (r := r) (s := s) (by omega) (by omega)
              q₂.toQuotient).toAdd))
        rw [← map_mul, ← ofAdd_add]
        congr 2
        simp [map_mul, toAdd_mul] }
  proj_apply' := fun q ↦ by
    apply Additive.toMul.injective
    apply (twoBoundaryQuotientEquiv (R := R) (n := n) (r := r) (s := s)
      (by omega) (by omega)).injective
    change twoBoundaryQuotientEquiv (R := R) (n := n) (r := r) (s := s) (by omega) (by omega)
      (QuotientGroup.mk ((twoBoundaryEquiv hrs).symm (Multiplicative.ofAdd (0,
        (twoBoundaryQuotientEquiv (R := R) (n := n) (r := r) (s := s) (by omega) (by omega)
          q.toQuotient).toAdd)))) =
      twoBoundaryQuotientEquiv (R := R) (n := n) (r := r) (s := s) (by omega) (by omega)
        q.toQuotient
    rw [twoBoundaryQuotientEquiv_mk, twoBoundaryEquiv_symm_apply]
    exact (twoBoundaryHom_twoBoundaryMk (R := R) (n := n) (r := r) (s := s)
      (by omega) (by omega) 0 _ _).trans (ofAdd_toAdd _)

instance : Nonempty (twoBoundaryShortExact hrs β htriv).AddSection :=
  ⟨twoBoundaryAddSection hrs β htriv⟩

end Sequence

end TwistedModules

/-! ### Lifting in the split and nonsplit cases -/

section Lifting

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
private theorem twoBoundary_incl_corner_eq {R : Type} [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] {n r s : ℕ} [NeZero n] [DistribMulAction Γ R]
    (hrs : r + s < n)
    (β : Γ →* upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R))
    (htriv : ∀ (g : Γ) (t : R), g • t = t) (b : TwoBoundaryModule hrs β)
    (h0 : (twoBoundaryShortExact hrs β htriv).proj b = 0) :
    (twoBoundaryShortExact hrs β htriv).incl
      (((b.toSubgroup.val : GL (Fin (n + 1)) R) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) R) 0 (Fin.last n)) = b := by
  obtain ⟨t, ht⟩ := ((twoBoundaryShortExact hrs β htriv).exact b).1 h0
  have h1 := congrArg (fun x : TwoBoundaryModule hrs β ↦
    ((x.toSubgroup.val : GL (Fin (n + 1)) R) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) R) 0 (Fin.last n)) ht
  have hincl_t : (((twoBoundaryShortExact hrs β htriv).incl t).toSubgroup.val :
      GL (Fin (n + 1)) R) 0 (Fin.last n) = t := by
    change (((cornerHom (R := R) (n := n) (Multiplicative.ofAdd t) :
        upperUnitriangularGroup (Fin (n + 1)) R) : GL (Fin (n + 1)) R) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) R) 0 (Fin.last n) = t
    rw [cornerHom_apply, coe_transvection_apply_same, toAdd_ofAdd]
  rwa [← (hincl_t.symm.trans h1)]

/-- Recover the boundary retraction `P →* Multiplicative (ZMod m)` and its equivariance from an
equivariant additive section of `twoBoundaryShortExact`. -/
private theorem exists_retraction_of_equivariantSection {m n r s : ℕ} [NeZero n]
    (hrs' : r + s < n)
    [DistribMulAction Γ (ZMod m)]
    (htriv : ∀ (g : Γ) (t : ZMod m), g • t = t)
    (β : Γ →* upperUnitriangularGroup (Fin (n + 1)) (ZMod m) ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) (ZMod m)))
    (hβ : IsOpen (β.ker : Set Γ))
    (s₀ : let _ := continuousSMul_twoBoundaryModule hrs' β hβ;
          let _ := continuousSMul_twoBoundaryQuotientModule hrs' β hβ;
          (twoBoundaryShortExact hrs' β htriv).AddSection)
    (hs₀ : let _ := continuousSMul_twoBoundaryModule hrs' β hβ;
           let _ := continuousSMul_twoBoundaryQuotientModule hrs' β hβ;
           ∀ (g : Γ) (q : TwoBoundaryQuotientModule hrs' β), s₀ (g • q) = g • s₀ q) :
    ∃ f : twoBoundarySubgroup (R := ZMod m) n r s →* Multiplicative (ZMod m),
      (∀ Q : twoBoundarySubgroup (R := ZMod m) n r s,
        (Q : upperUnitriangularGroup (Fin (n + 1)) (ZMod m)) ∈
            Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) (ZMod m)) →
          (f Q).toAdd =
            ((Q : GL (Fin (n + 1)) (ZMod m)) :
              Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod m)) 0 (Fin.last n)) ∧
      (∀ (g : Γ) (M : upperUnitriangularGroup (Fin (n + 1)) (ZMod m)),
        (QuotientGroup.mk M : upperUnitriangularGroup (Fin (n + 1)) (ZMod m) ⧸
          Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) (ZMod m))) = β g →
        ∀ (Q : upperUnitriangularGroup (Fin (n + 1)) (ZMod m))
          (hQ : Q ∈ twoBoundarySubgroup (R := ZMod m) n r s),
          f ⟨M * Q * M⁻¹, twoBoundarySubgroup_normal.conj_mem Q hQ M⟩ = f ⟨Q, hQ⟩) := by
  let _ := continuousSMul_twoBoundaryModule hrs' β hβ
  let _ := continuousSMul_twoBoundaryQuotientModule hrs' β hβ
  let S := twoBoundaryShortExact hrs' β htriv
  let ret : TwoBoundaryModule hrs' β → ZMod m := fun b ↦
    ((b - s₀ (S.proj b)).toSubgroup.val : GL (Fin (n + 1)) (ZMod m)) 0 (Fin.last n)
  have hincl (b : TwoBoundaryModule hrs' β) : S.incl (ret b) = b - s₀ (S.proj b) :=
    twoBoundary_incl_corner_eq hrs' β htriv (b - s₀ (S.proj b)) (by simp [S])
  let f : twoBoundarySubgroup (R := ZMod m) n r s →* Multiplicative (ZMod m) :=
    { toFun := fun Q ↦ Multiplicative.ofAdd (ret (TwoBoundaryModule.ofSubgroup hrs' β Q))
      map_one' := congrArg Multiplicative.ofAdd (S.incl_injective (by
        rw [hincl, map_zero, show TwoBoundaryModule.ofSubgroup hrs' β 1 = 0 from rfl,
          map_zero, map_zero, sub_self]))
      map_mul' := fun Q Q' ↦ Multiplicative.toAdd.injective <| S.incl_injective <| by
        rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, map_add, hincl, hincl, hincl]
        change (TwoBoundaryModule.ofSubgroup hrs' β Q + TwoBoundaryModule.ofSubgroup hrs' β Q') -
          s₀ (S.proj (TwoBoundaryModule.ofSubgroup hrs' β Q +
            TwoBoundaryModule.ofSubgroup hrs' β Q')) = _
        simp only [map_add]; abel }
  refine ⟨f, fun Q hQ ↦ ?_, fun g M hM Q hQ ↦ ?_⟩
  · obtain ⟨t, ht⟩ := (range_cornerHom (R := ZMod m) (n := n)).symm ▸ hQ
    have hQeq : TwoBoundaryModule.ofSubgroup hrs' β Q = S.incl t.toAdd :=
      congrArg (TwoBoundaryModule.ofSubgroup hrs' β) (Subtype.ext (by
        change Q.val = cornerHom (Multiplicative.ofAdd t.toAdd); rw [ofAdd_toAdd]; exact ht.symm))
    have ht_ret : ret (S.incl t.toAdd) = t.toAdd :=
      S.incl_injective (by rw [hincl, S.proj_incl, map_zero, sub_zero])
    calc (f Q).toAdd = t.toAdd := by rw [← ht_ret]; simp [f, hQeq]
      _ = _ := by rw [← ht, cornerHom_apply, coe_transvection_apply_same]
  · refine Multiplicative.toAdd.injective <| S.incl_injective ?_
    let b := TwoBoundaryModule.ofSubgroup hrs' β ⟨Q, hQ⟩
    have hact : TwoBoundaryModule.ofSubgroup hrs' β
        ⟨M * Q * M⁻¹, twoBoundarySubgroup_normal.conj_mem Q hQ M⟩ = g • b :=
      congrArg (TwoBoundaryModule.ofSubgroup hrs' β)
        (Subtype.ext (coe_smul_twoBoundaryModule_of_mk hrs' β g b hM).symm)
    have h1 : S.incl (ret (g • b)) = S.incl (ret b) := by
      rw [hincl, hincl, S.proj_equivariant, hs₀, ← smul_sub, ← hincl, ← S.incl_equivariant, htriv]
    exact (congrArg S.incl (by
      change ret (TwoBoundaryModule.ofSubgroup hrs' β ⟨M * Q * M⁻¹, _⟩) = ret (g • b)
      rw [hact])).trans h1

/-- **Refined lifting when the twisted boundary sequence splits.** For `R = ℤ/m` and
`r + s + 1 = n`, if the splitting class of `twoBoundaryShortExact` vanishes, then `β` lands in the
image of the stabilizer of an equivariant boundary retraction and lifts directly to `Uₙ₊₁(ℤ/m)`. -/
theorem exists_lift_of_explicitSplittingClass_eq_zero {m n r s : ℕ} [NeZero n]
    (hrs : r + s + 1 = n)
    [DistribMulAction Γ (ZMod m)] [ContinuousSMul Γ (ZMod m)]
    (htriv : ∀ (g : Γ) (t : ZMod m), g • t = t)
    (β : Γ →* upperUnitriangularGroup (Fin (n + 1)) (ZMod m) ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) (ZMod m)))
    (hβ : IsOpen (β.ker : Set Γ))
    (hsplit :
      let _ := continuousSMul_twoBoundaryModule (by omega : r + s < n) β hβ;
      let _ := continuousSMul_twoBoundaryQuotientModule (by omega : r + s < n) β hβ;
      (twoBoundaryShortExact (by omega : r + s < n) β htriv).explicitSplittingClass = 0) :
    ∃ ρ' : Γ →* upperUnitriangularGroup (Fin (n + 1)) (ZMod m),
      IsOpen (ρ'.ker : Set Γ) ∧ (QuotientGroup.mk' _).comp ρ' = β := by
  have hrs' : r + s < n := by omega
  let _ := continuousSMul_twoBoundaryModule hrs' β hβ
  let _ := continuousSMul_twoBoundaryQuotientModule hrs' β hβ
  obtain ⟨s₀, hs₀⟩ :=
    ((twoBoundaryShortExact hrs' β htriv).explicitSplittingClass_eq_zero_iff).1 hsplit
  obtain ⟨f, hf_center, hf_conj⟩ :=
    exists_retraction_of_equivariantSection hrs' htriv β hβ s₀ hs₀
  obtain ⟨u, v, hu, hv, huv⟩ := exists_twoBoundaryRetraction_eq hrs' f hf_center
  have hrange : β.range ≤ (twoBoundaryStabilizer n r s u v).map (QuotientGroup.mk' _) := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective (β g)
    refine ⟨M, (mem_twoBoundaryStabilizer_iff u v).2 fun Q hQ ↦ ?_, hM⟩
    have hret_eq : (twoBoundaryRetraction hrs' u v
        ⟨M * Q * M⁻¹, twoBoundarySubgroup_normal.conj_mem Q hQ M⟩).toAdd =
        (twoBoundaryRetraction hrs' u v ⟨Q, hQ⟩).toAdd := by
      rw [huv]
      exact congrArg Multiplicative.toAdd (hf_conj g M hM Q hQ)
    simpa only [toAdd_twoBoundaryRetraction_apply] using hret_eq
  obtain ⟨ρ', hρ'comp, hker⟩ := exists_lift_of_range_le_map_twoBoundaryStabilizer
    (by omega : r < n) (by omega : s < n) (by omega : n ≤ r + s + 1) hu hv β hrange
  exact ⟨ρ', hker ▸ hβ, hρ'comp⟩

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
/-- Multiplication identity combining a twisted boundary cochain lift `cHat` and the corner-zero
section `α̂ = cornerSection ∘ β`: the defect of `g ↦ cHat g * α̂ g` is the sum of the boundary
connecting cocycle and the corner factor set. -/
private theorem mul_twoBoundaryLift_eq {R : Type} [Ring R] {n r s : ℕ} [NeZero n]
    (hrs : r + s < n)
    {β : Γ →* upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)}
    {cHat : Γ → twoBoundarySubgroup (R := R) n r s} {a : Γ × Γ → R}
    (ha : ∀ g h : Γ,
      cornerHom (Multiplicative.ofAdd (a (g, h))) =
        (cornerSection (β g) * (cHat h).val * (cornerSection (β g))⁻¹) *
          (cHat (g * h)).val⁻¹ * (cHat g).val)
    (g h : Γ) :
    ((cHat g).val * cornerSection (β g)) * ((cHat h).val * cornerSection (β h)) =
      cornerHom (Multiplicative.ofAdd (a (g, h) + (cornerFactorSet (β g, β h)).toAdd)) *
        ((cHat (g * h)).val * cornerSection (β (g * h))) := by
  have hcomm (t : Multiplicative R) (u : upperUnitriangularGroup (Fin (n + 1)) R) :
      u * cornerHom t = cornerHom t * u := Subgroup.mem_center_iff.1 (cornerHom_mem_center t) u
  have hc := isMulCommutative_twoBoundarySubgroup (R := R) hrs
  have hm1 : (cornerSection (β g) * (cHat h).val * (cornerSection (β g))⁻¹) ∈
      twoBoundarySubgroup (R := R) n r s :=
    twoBoundarySubgroup_normal.conj_mem _ (cHat h).property _
  have hAB : (cornerSection (β g) * (cHat h).val * (cornerSection (β g))⁻¹) * (cHat g).val =
      cornerHom (Multiplicative.ofAdd (a (g, h))) * (cHat (g * h)).val := by
    have hci : (cHat (g * h)).val⁻¹ * (cHat g).val = (cHat g).val * (cHat (g * h)).val⁻¹ :=
      congrArg Subtype.val (hc.is_comm.comm (cHat (g * h))⁻¹ (cHat g))
    rw [ha g h]
    calc (cornerSection (β g) * (cHat h).val * (cornerSection (β g))⁻¹) * (cHat g).val
        = (cornerSection (β g) * (cHat h).val * (cornerSection (β g))⁻¹) *
            ((cHat g).val * (cHat (g * h)).val⁻¹) * (cHat (g * h)).val := by group
      _ = _ := by rw [← hci]; group
  have hrearr : (cHat g).val * (cornerSection (β g) * (cHat h).val * (cornerSection (β g))⁻¹) =
      (cornerSection (β g) * (cHat h).val * (cornerSection (β g))⁻¹) * (cHat g).val :=
    congrArg Subtype.val (hc.is_comm.comm (cHat g) (⟨_, hm1⟩ : twoBoundarySubgroup (R := R) n r s))
  calc ((cHat g).val * cornerSection (β g)) * ((cHat h).val * cornerSection (β h))
      = ((cHat g).val * (cornerSection (β g) * (cHat h).val * (cornerSection (β g))⁻¹)) *
          (cornerSection (β g) * cornerSection (β h)) := by group
    _ = (cornerHom (Multiplicative.ofAdd (a (g, h))) * (cHat (g * h)).val) *
          (cornerSection (β g * β h) * cornerHom (cornerFactorSet (β g, β h))) := by
        rw [hrearr, hAB, cornerSection_mul_cornerSection, ← cornerFactorSet_apply]
    _ = cornerHom (Multiplicative.ofAdd (a (g, h) + (cornerFactorSet (β g, β h)).toAdd)) *
          ((cHat (g * h)).val * cornerSection (β (g * h))) := by
        rw [← β.map_mul g h, ofAdd_add, map_mul, ofAdd_toAdd]
        rw [hcomm (cornerFactorSet (β g, β h)) (cornerSection (β g * β h))]
        have hch := hcomm (cornerFactorSet (β g, β h)) (cHat (g * h)).val
        calc (cornerHom (Multiplicative.ofAdd (a (g, h))) * (cHat (g * h)).val) *
              (cornerHom (cornerFactorSet (β g, β h)) * cornerSection (β g * β h))
            = cornerHom (Multiplicative.ofAdd (a (g, h))) *
                ((cHat (g * h)).val * cornerHom (cornerFactorSet (β g, β h))) *
                cornerSection (β g * β h) := by group
          _ = cornerHom (Multiplicative.ofAdd (a (g, h))) *
                cornerHom (cornerFactorSet (β g, β h)) *
                ((cHat (g * h)).val * cornerSection (β g * β h)) := by rw [hch]; group
          _ = _ := by rw [← map_mul]

/-- **Obstruction cancellation through `P_(r,s)`.** For `r + s < n`, if `-β*u` lies in the image
of `δ¹ : H¹(Γ, P_(r,s)/Z) → H²(Γ, R)`, then `β` agrees modulo `P_(r,s)` with a continuous
homomorphism `ρ' : Γ → Uₙ₊₁(R)`. -/
theorem exists_twoBoundary_lift_of_neg_pullbackCornerExtensionClass_mem_range
    {R : Type} [Ring R] [TopologicalSpace R] [DiscreteTopology R]
    [DistribMulAction Γ R] [ContinuousSMul Γ R] {n r s : ℕ} [NeZero n]
    (hrs : r + s < n) (htriv : ∀ (g : Γ) (t : R), g • t = t)
    (β : Γ →* upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R))
    (hβ : IsOpen (β.ker : Set Γ))
    (hmem :
      let _ := continuousSMul_twoBoundaryModule hrs β hβ;
      let _ := continuousSMul_twoBoundaryQuotientModule hrs β hβ;
      -pullbackCornerExtensionClass htriv β hβ ∈
        Set.range (twoBoundaryShortExact hrs β htriv).explicitDelta1) :
    ∃ ρ' : Γ →* upperUnitriangularGroup (Fin (n + 1)) R,
      IsOpen (ρ'.ker : Set Γ) ∧
        ∀ g : Γ, ∃ x : upperUnitriangularGroup (Fin (n + 1)) R,
          IsTwoBoundary n r s
              ((x : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) ∧
            (QuotientGroup.mk (ρ' g * x) : upperUnitriangularGroup (Fin (n + 1)) R ⧸
              Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) = β g := by
  let _ := continuousSMul_twoBoundaryModule hrs β hβ
  let _ := continuousSMul_twoBoundaryQuotientModule hrs β hβ
  let S := twoBoundaryShortExact hrs β htriv
  let s₀ := twoBoundaryAddSection hrs β htriv
  obtain ⟨c, hc⟩ := hmem
  induction c using QuotientAddGroup.induction_on with
  | _ f =>
    let cHat : Γ → twoBoundarySubgroup (R := R) n r s := fun g ↦ (s₀ (f.val g)).toSubgroup
    have hcont_e : Continuous (fun g : Γ ↦ s₀ (f.val g)) :=
      (continuous_of_discreteTopology (f := s₀)).comp (mem_Z1_iff.1 f.property).1
    have hproj_e (g : Γ) : S.proj (s₀ (f.val g)) = f.val g := s₀.proj_apply _
    let a : Γ × Γ → R := fun ⟨g, h⟩ ↦
      ((g • s₀ (f.val h) - s₀ (f.val (g * h)) + s₀ (f.val g)).toSubgroup.val :
        GL (Fin (n + 1)) R) 0 (Fin.last n)
    have ha_spec (g h : Γ) :
        S.incl (a (g, h)) = g • s₀ (f.val h) - s₀ (f.val (g * h)) + s₀ (f.val g) :=
      twoBoundary_incl_corner_eq hrs β htriv _ (by
        rw [map_add, map_sub, S.proj_equivariant, hproj_e, hproj_e, hproj_e,
          (mem_Z1_iff.1 f.property).2 g h]; abel)
    have ha_group (g h : Γ) :
        cornerHom (Multiplicative.ofAdd (a (g, h))) =
          (cornerSection (β g) * (cHat h).val * (cornerSection (β g))⁻¹) *
            (cHat (g * h)).val⁻¹ * (cHat g).val := by
      have := congrArg (fun x : TwoBoundaryModule hrs β ↦ x.toSubgroup.val) (ha_spec g h)
      have hsmul := coe_smul_twoBoundaryModule_of_mk hrs β g (s₀ (f.val h))
        (mk_cornerSection (β g))
      change cornerHom (Multiplicative.ofAdd (a (g, h))) =
        (g • s₀ (f.val h)).toSubgroup.val * (cHat (g * h)).val⁻¹ * (cHat g).val at this
      rwa [hsmul] at this
    have hδ : H2pi Γ R ⟨a, mem_Z2_of_injective_comp_eq_d1 S.incl_injective S.incl_equivariant
        hcont_e ha_spec⟩ = -pullbackCornerExtensionClass htriv β hβ :=
      (S.explicitDelta1_apply f hcont_e hproj_e ha_spec).symm.trans hc
    rw [pullbackCornerExtensionClass_eq_H2pi, eq_neg_iff_add_eq_zero, ← map_add] at hδ
    have hdef (g h : Γ) :
        cornerHom (Multiplicative.ofAdd (a (g, h) + (cornerFactorSet (β g, β h)).toAdd)) =
          ((cHat g).val * cornerSection (β g)) * ((cHat h).val * cornerSection (β h)) *
            ((cHat (g * h)).val * cornerSection (β (g * h)))⁻¹ :=
      eq_mul_inv_of_mul_eq (mul_twoBoundaryLift_eq hrs ha_group g h).symm
    obtain ⟨ξ, ρ', hξcont, hρ'⟩ := exists_central_mul_hom_of_H2pi_eq_zero htriv hdef hδ
    have hρ'open : IsOpen (ρ'.ker : Set Γ) :=
      isOpen_ker_of_central_mul ρ' hξcont
        ((hcont_e.isOpen_preimage {TwoBoundaryModule.ofSubgroup hrs β (cHat 1)}
          (isOpen_discrete _)).inter hβ) ⟨rfl, one_mem _⟩ fun g ⟨hcg, hβg⟩ hξg ↦ by
        have hc1 : cHat g = cHat 1 := Additive.ofMul.injective hcg
        rw [hρ' g, hρ' 1, hξg, hc1, MonoidHom.mem_ker.1 hβg, β.map_one]
    refine ⟨ρ', hρ'open, fun g ↦ ?_⟩
    let x := (cornerSection (β g))⁻¹ * (cHat g).val⁻¹ * cornerSection (β g)
    have hx : x ∈ twoBoundarySubgroup (R := R) n r s := by
      simpa only [x, inv_inv] using twoBoundarySubgroup_normal.conj_mem (cHat g).val⁻¹
        (inv_mem (cHat g).property) (cornerSection (β g))⁻¹
    refine ⟨x, mem_twoBoundarySubgroup_iff.1 hx, ?_⟩
    have hprod : ρ' g * x = cornerHom (Multiplicative.ofAdd (ξ g)) * cornerSection (β g) := by
      rw [hρ' g]; simp only [x]; group
    rw [hprod, QuotientGroup.mk_mul,
      (QuotientGroup.eq_one_iff _).2 (cornerHom_mem_center _), one_mul, mk_cornerSection]

/-- **Refined lifting from degree-one duality.** Over `𝔽_p` (`p` prime) with `r + s + 1 = n`,
suppose `N` is a discrete `Γ`-module equivariantly isomorphic to `𝔽_p` (with trivial `Γ`-action)
such that Tate's degree-one duality map `dualityMap1 Γ (P_(r,s)/Z) N` is surjective. Then every
continuous homomorphism `β : Γ → Uₙ₊₁(𝔽_p)/Z` agrees modulo `P_(r,s)` with a continuous
homomorphism `ρ' : Γ → Uₙ₊₁(𝔽_p)`. -/
theorem exists_twoBoundary_lift_of_surjective_dualityMap1 {p n r s : ℕ} [Fact p.Prime] [NeZero n]
    (hrs : r + s + 1 = n)
    [DistribMulAction Γ (ZMod p)] [ContinuousSMul Γ (ZMod p)]
    (htriv : ∀ (g : Γ) (t : ZMod p), g • t = t)
    (β : Γ →* upperUnitriangularGroup (Fin (n + 1)) (ZMod p) ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) (ZMod p)))
    (hβ : IsOpen (β.ker : Set Γ))
    {N : Type} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction Γ N]
    [ContinuousSMul Γ N]
    (e : ZMod p ≃+ N) (he : ∀ (g : Γ) (t : ZMod p), e (g • t) = g • e t)
    (hsurj :
      let _ := continuousSMul_twoBoundaryQuotientModule (by omega : r + s < n) β hβ
      Function.Surjective (dualityMap1 Γ (TwoBoundaryQuotientModule (by omega : r + s < n) β) N)) :
    ∃ ρ' : Γ →* upperUnitriangularGroup (Fin (n + 1)) (ZMod p),
      IsOpen (ρ'.ker : Set Γ) ∧
        ∀ g : Γ, ∃ x : upperUnitriangularGroup (Fin (n + 1)) (ZMod p),
          IsTwoBoundary n r s
              ((x : GL (Fin (n + 1)) (ZMod p)) : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) ∧
            (QuotientGroup.mk (ρ' g * x) : upperUnitriangularGroup (Fin (n + 1)) (ZMod p) ⧸
              Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) (ZMod p))) = β g := by
  have hrs' : r + s < n := by omega
  let _ := continuousSMul_twoBoundaryModule hrs' β hβ
  let _ := continuousSMul_twoBoundaryQuotientModule hrs' β hβ
  let S := twoBoundaryShortExact hrs' β htriv
  by_cases hγ : S.explicitDiscreteSplittingClass = 0
  · obtain ⟨ρ', hρ', hcomp⟩ := exists_lift_of_explicitSplittingClass_eq_zero hrs htriv β hβ
      (S.explicitSplittingClass_eq_zero_iff.2 (S.explicitDiscreteSplittingClass_eq_zero_iff.1 hγ))
    exact ⟨ρ', hρ', fun g ↦ ⟨1, mem_twoBoundarySubgroup_iff.1 (one_mem _),
      by simpa using congrFun (congrArg DFunLike.coe hcomp) g⟩⟩
  · have hδsurj := S.explicitDelta1_surjective_of_surjective_dualityMap1 e he hsurj hγ
    exact exists_twoBoundary_lift_of_neg_pullbackCornerExtensionClass_mem_range hrs' htriv β hβ
      (hδsurj _)

end Lifting

end TauCeti.ContCohomology
