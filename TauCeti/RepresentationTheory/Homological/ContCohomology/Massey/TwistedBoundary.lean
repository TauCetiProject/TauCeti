/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.BoundaryRetraction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Massey.CornerClass
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SplittingTorsor.ExplicitDelta1
import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import TauCeti.Topology.Algebra.Group.DiscreteCoordinates

/-!
# The twisted boundary sequence and refined lifting modulo `P_(r,s)`

Let `Γ` be a topological group, `R` a discrete ring with trivial `Γ`-action, `r, s : ℕ`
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

* If `-β*u` lies in the image of the connecting map `δ¹ : H¹(Γ, P/Z) → H²(Γ, R)`, then `β` agrees
  modulo `P` with a continuous homomorphism `Γ → U`
  (`TauCeti.ContCohomology.exists_twoBoundary_lift_of_neg_pullbackCornerExtensionClass_mem_range`).
* Over `R = ℤ/m` with `r + s + 1 = n`, if the splitting class vanishes, then `β` lifts directly to
  a continuous homomorphism `Γ → U`
  (`TauCeti.ContCohomology.exists_lift_of_explicitSplittingClass_eq_zero`).
* Combining the split and nonsplit cases, over `R = 𝔽_p` (`p` prime) with `r + s + 1 = n`, given
  a continuous homomorphism `β : Γ → Uₙ₊₁(𝔽_p)/Z`, if Tate's degree-one duality map
  `dualityMap1 Γ (P/Z) 𝔽_p` is surjective for the conjugation action induced by `β` on `P/Z`, then
  `β` agrees modulo `P` with a continuous homomorphism `Γ → U`
  (`TauCeti.ContCohomology.exists_twoBoundary_lift_of_surjective_dualityMap1`).

## Main definitions

* `TauCeti.ContCohomology.TwoBoundaryModule` and
  `TauCeti.ContCohomology.TwoBoundaryQuotientModule`: `P` and `P/Z` with their conjugation
  `Γ`-actions induced by `β`.
* `TauCeti.ContCohomology.twoBoundaryShortExact` and
  `TauCeti.ContCohomology.twoBoundaryAddSection`: the twisted boundary short exact sequence and
  its canonical additive section.

## Main statements

* `TauCeti.ContCohomology.twoBoundaryShortExact_restrict_explicitSplittingClass`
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

/-! ### The twisted boundary modules -/

section TwistedModules

variable {Γ : Type*} [Group Γ] {R : Type*} [Ring R] {n r s : ℕ}

/-- The two-boundary subgroup `P_(r,s)` with `r + s < n`, written additively and carrying the
conjugation action of `Γ` through a homomorphism `β : Γ → Uₙ₊₁(R)/Z`. -/
@[ext]
structure TwoBoundaryModule (hrs : r + s < n)
    (β : Γ →* upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) : Type _ where
  /-- View an element of `P_(r,s)` in `TwoBoundaryModule`. -/
  ofSubgroup ::
  /-- The underlying element of `P_(r,s)` of a term in `TwoBoundaryModule`. -/
  toSubgroup : twoBoundarySubgroup (R := R) n r s

/-- The quotient `P_(r,s)/Z` with `r + s < n`, written additively and carrying the conjugation
action of `Γ` through a homomorphism `β : Γ → Uₙ₊₁(R)/Z`. -/
@[ext]
structure TwoBoundaryQuotientModule (hrs : r + s < n)
    (β : Γ →* upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) : Type _ where
  /-- View an element of `P_(r,s)/Z` in `TwoBoundaryQuotientModule`. -/
  ofQuotient ::
  /-- The underlying element of `P_(r,s)/Z` of a term in `TwoBoundaryQuotientModule`. -/
  toQuotient : twoBoundarySubgroup (R := R) n r s ⧸
    (superdiagonalSubgroup (n := n + 1) n).subgroupOf (twoBoundarySubgroup n r s)

variable (hrs : r + s < n)
  (β : Γ →* upperUnitriangularGroup (Fin (n + 1)) R ⧸
    Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R))

open scoped IsMulCommutative in
noncomputable instance : AddCommGroup (TwoBoundaryModule hrs β) :=
  have := isMulCommutative_twoBoundarySubgroup (R := R) hrs
  Equiv.addCommGroup
    ⟨fun x ↦ Additive.ofMul x.toSubgroup, fun x ↦ ⟨Additive.toMul x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance : TopologicalSpace (TwoBoundaryModule hrs β) := ⊥

instance : DiscreteTopology (TwoBoundaryModule hrs β) := ⟨rfl⟩

open scoped IsMulCommutative in
noncomputable instance : AddCommGroup (TwoBoundaryQuotientModule hrs β) :=
  have := isMulCommutative_twoBoundarySubgroup (R := R) hrs
  letI := QuotientGroup.Quotient.commGroup
    ((superdiagonalSubgroup (n := n + 1) n).subgroupOf (twoBoundarySubgroup (R := R) n r s))
  Equiv.addCommGroup
    ⟨fun x ↦ Additive.ofMul x.toQuotient, fun x ↦ ⟨Additive.toMul x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance : TopologicalSpace (TwoBoundaryQuotientModule hrs β) := ⊥

instance : DiscreteTopology (TwoBoundaryQuotientModule hrs β) := ⟨rfl⟩

@[simp]
theorem TwoBoundaryModule.toSubgroup_zero :
    (0 : TwoBoundaryModule hrs β).toSubgroup = 1 := rfl

@[simp]
theorem TwoBoundaryModule.toSubgroup_add (x y : TwoBoundaryModule hrs β) :
    (x + y).toSubgroup = x.toSubgroup * y.toSubgroup := rfl

@[simp]
theorem TwoBoundaryModule.toSubgroup_neg (x : TwoBoundaryModule hrs β) :
    (-x).toSubgroup = x.toSubgroup⁻¹ := rfl

@[simp]
theorem TwoBoundaryModule.toSubgroup_sub (x y : TwoBoundaryModule hrs β) :
    (x - y).toSubgroup = x.toSubgroup * y.toSubgroup⁻¹ := by
  rw [sub_eq_add_neg, TwoBoundaryModule.toSubgroup_add, TwoBoundaryModule.toSubgroup_neg]

@[simp]
theorem TwoBoundaryModule.toSubgroup_nsmul (k : ℕ) (x : TwoBoundaryModule hrs β) :
    (k • x).toSubgroup = x.toSubgroup ^ k := rfl

@[simp]
theorem TwoBoundaryModule.toSubgroup_zsmul (k : ℤ) (x : TwoBoundaryModule hrs β) :
    (k • x).toSubgroup = x.toSubgroup ^ k := rfl

@[simp]
theorem TwoBoundaryModule.ofSubgroup_one :
    (TwoBoundaryModule.ofSubgroup (hrs := hrs) (β := β) 1) = 0 := rfl

@[simp]
theorem TwoBoundaryModule.ofSubgroup_mul (x y : twoBoundarySubgroup (R := R) n r s) :
    (TwoBoundaryModule.ofSubgroup (hrs := hrs) (β := β) (x * y)) =
      TwoBoundaryModule.ofSubgroup x + TwoBoundaryModule.ofSubgroup y := rfl

@[simp]
theorem TwoBoundaryModule.ofSubgroup_inv (x : twoBoundarySubgroup (R := R) n r s) :
    (TwoBoundaryModule.ofSubgroup (hrs := hrs) (β := β) x⁻¹) =
      -TwoBoundaryModule.ofSubgroup x := rfl

@[simp]
theorem TwoBoundaryQuotientModule.toQuotient_zero :
    (0 : TwoBoundaryQuotientModule hrs β).toQuotient = 1 := rfl

@[simp]
theorem TwoBoundaryQuotientModule.toQuotient_add (x y : TwoBoundaryQuotientModule hrs β) :
    (x + y).toQuotient = x.toQuotient * y.toQuotient := rfl

@[simp]
theorem TwoBoundaryQuotientModule.toQuotient_neg (x : TwoBoundaryQuotientModule hrs β) :
    (-x).toQuotient = x.toQuotient⁻¹ := rfl

@[simp]
theorem TwoBoundaryQuotientModule.toQuotient_sub (x y : TwoBoundaryQuotientModule hrs β) :
    (x - y).toQuotient = x.toQuotient * y.toQuotient⁻¹ := by
  rw [sub_eq_add_neg, TwoBoundaryQuotientModule.toQuotient_add,
    TwoBoundaryQuotientModule.toQuotient_neg]

@[simp]
theorem TwoBoundaryQuotientModule.toQuotient_nsmul (k : ℕ)
    (x : TwoBoundaryQuotientModule hrs β) :
    (k • x).toQuotient = x.toQuotient ^ k := rfl

@[simp]
theorem TwoBoundaryQuotientModule.toQuotient_zsmul (k : ℤ)
    (x : TwoBoundaryQuotientModule hrs β) :
    (k • x).toQuotient = x.toQuotient ^ k := rfl

@[simp]
theorem TwoBoundaryQuotientModule.ofQuotient_one :
    (TwoBoundaryQuotientModule.ofQuotient (hrs := hrs) (β := β) 1) = 0 := rfl

@[simp]
theorem TwoBoundaryQuotientModule.ofQuotient_mul
    (x y : twoBoundarySubgroup (R := R) n r s ⧸
      (superdiagonalSubgroup (n := n + 1) n).subgroupOf (twoBoundarySubgroup n r s)) :
    (TwoBoundaryQuotientModule.ofQuotient (hrs := hrs) (β := β) (x * y)) =
      TwoBoundaryQuotientModule.ofQuotient x + TwoBoundaryQuotientModule.ofQuotient y := rfl

@[simp]
theorem TwoBoundaryQuotientModule.ofQuotient_inv
    (x : twoBoundarySubgroup (R := R) n r s ⧸
      (superdiagonalSubgroup (n := n + 1) n).subgroupOf (twoBoundarySubgroup n r s)) :
    (TwoBoundaryQuotientModule.ofQuotient (hrs := hrs) (β := β) x⁻¹) =
      -TwoBoundaryQuotientModule.ofQuotient x := rfl

private noncomputable def twoBoundaryModuleAddEquiv :
    Additive (twoBoundarySubgroup (R := R) n r s) ≃+ TwoBoundaryModule hrs β where
  toFun x := TwoBoundaryModule.ofSubgroup (Additive.toMul x)
  invFun x := Additive.ofMul x.toSubgroup
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private noncomputable def twoBoundaryQuotientModuleAddEquiv :
    TwoBoundaryQuotientModule hrs β ≃+
      Additive (twoBoundarySubgroup (R := R) n r s ⧸
        (superdiagonalSubgroup (n := n + 1) n).subgroupOf (twoBoundarySubgroup n r s)) where
  toFun x := Additive.ofMul x.toQuotient
  invFun x := TwoBoundaryQuotientModule.ofQuotient (Additive.toMul x)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

instance [Finite R] : Finite (TwoBoundaryModule hrs β) :=
  Finite.of_equiv _ ((twoBoundaryEquiv (R := R) hrs).symm.toEquiv.trans
    (Multiplicative.toAdd.trans (twoBoundaryModuleAddEquiv hrs β).toEquiv))

instance [Finite R] : Finite (TwoBoundaryQuotientModule hrs β) :=
  Finite.of_equiv _
    ((twoBoundaryQuotientEquiv (R := R) (by omega) (by omega)).symm.toEquiv.trans
      (Multiplicative.toAdd.trans (twoBoundaryQuotientModuleAddEquiv hrs β).symm.toEquiv))

/-- `Γ` acts on `TwoBoundaryModule` by conjugation through `β`. -/
noncomputable instance : DistribMulAction Γ (TwoBoundaryModule hrs β) :=
  letI : MulDistribMulAction Γ (twoBoundarySubgroup (R := R) n r s) :=
    MulDistribMulAction.compHom _
      ((twoBoundaryConjHom (R := R) (n := n) (r := r) (s := s)).comp β)
  ({ toFun := fun x ↦ Additive.ofMul x.toSubgroup
     invFun := fun x ↦ TwoBoundaryModule.ofSubgroup (Additive.toMul x)
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl
     map_add' := fun _ _ ↦ rfl } :
    TwoBoundaryModule hrs β ≃+ Additive (twoBoundarySubgroup (R := R) n r s)).distribMulAction Γ

/-- The action on `TwoBoundaryModule` is computed by `twoBoundaryConjHom`. -/
@[simp]
theorem TwoBoundaryModule.toSubgroup_smul (g : Γ) (x : TwoBoundaryModule hrs β) :
    (g • x).toSubgroup =
      twoBoundaryConjHom (R := R) (n := n) (r := r) (s := s) (β g) x.toSubgroup :=
  rfl

/-- Conjugation by any lift `u` of `β g` computes the `Γ`-action on `TwoBoundaryModule`. -/
theorem coe_smul_twoBoundaryModule_of_mk (g : Γ) (x : TwoBoundaryModule hrs β)
    {u : upperUnitriangularGroup (Fin (n + 1)) R}
    (hu : (QuotientGroup.mk u : upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) = β g) :
    ((g • x).toSubgroup.val : upperUnitriangularGroup (Fin (n + 1)) R) =
      u * x.toSubgroup.val * u⁻¹ := by
  rw [TwoBoundaryModule.toSubgroup_smul, ← hu, twoBoundaryConjHom_mk, MulAut.conjNormal_apply]

/-- `Γ` acts on `TwoBoundaryQuotientModule` by the induced conjugation action through `β`. -/
noncomputable instance : DistribMulAction Γ (TwoBoundaryQuotientModule hrs β) :=
  letI : MulDistribMulAction Γ (twoBoundarySubgroup (R := R) n r s ⧸
      (superdiagonalSubgroup (n := n + 1) n).subgroupOf (twoBoundarySubgroup n r s)) :=
    MulDistribMulAction.compHom _
      ((twoBoundaryQuotientConjHom (R := R) (n := n) (r := r) (s := s)).comp β)
  ({ toFun := fun x ↦ Additive.ofMul x.toQuotient
     invFun := fun x ↦ TwoBoundaryQuotientModule.ofQuotient (Additive.toMul x)
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl
     map_add' := fun _ _ ↦ rfl } :
    TwoBoundaryQuotientModule hrs β ≃+
      Additive (twoBoundarySubgroup (R := R) n r s ⧸
        (superdiagonalSubgroup (n := n + 1) n).subgroupOf (twoBoundarySubgroup n r s))).distribMulAction Γ

/-- The action on `TwoBoundaryQuotientModule` is computed by `twoBoundaryQuotientConjHom`. -/
@[simp]
theorem TwoBoundaryQuotientModule.toQuotient_smul (g : Γ) (x : TwoBoundaryQuotientModule hrs β) :
    (g • x).toQuotient =
      twoBoundaryQuotientConjHom (R := R) (n := n) (r := r) (s := s) (β g) x.toQuotient :=
  rfl

/-- The action on `TwoBoundaryQuotientModule` is computed on representatives in
`TwoBoundaryModule`. -/
@[simp]
theorem smul_twoBoundaryQuotientModule_mk (g : Γ) (x : twoBoundarySubgroup (R := R) n r s) :
    g • (TwoBoundaryQuotientModule.ofQuotient (hrs := hrs) (β := β) (QuotientGroup.mk x)) =
      TwoBoundaryQuotientModule.ofQuotient
        (QuotientGroup.mk
          (g • TwoBoundaryModule.ofSubgroup (hrs := hrs) (β := β) x).toSubgroup) := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (β g)
  apply TwoBoundaryQuotientModule.ext
  simp only [TwoBoundaryQuotientModule.toQuotient_smul, TwoBoundaryModule.toSubgroup_smul, ← hu,
    twoBoundaryQuotientConjHom_mk, twoBoundaryConjHom_mk]

/-- If `m` kills `R`, then `m` kills `TwoBoundaryQuotientModule`. -/
theorem nsmul_twoBoundaryQuotientModule_eq_zero {m : ℕ} (hm : ∀ x : R, m • x = 0)
    (q : TwoBoundaryQuotientModule hrs β) : m • q = 0 := by
  have he := twoBoundaryQuotientEquiv (R := R) (n := n) (r := r) (s := s) (by omega) (by omega)
  apply TwoBoundaryQuotientModule.ext
  apply he.injective
  rw [TwoBoundaryQuotientModule.toQuotient_nsmul, TwoBoundaryQuotientModule.toQuotient_zero,
    map_pow, map_one]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  exact Prod.ext (funext fun _ ↦ hm _) (funext fun _ ↦ hm _)

section ContinuousAction

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]

/-- If `ker β` is open, the conjugation action of `Γ` on `TwoBoundaryModule` is continuous for
the discrete topology. -/
theorem continuousSMul_twoBoundaryModule (hβ : IsOpen (β.ker : Set Γ)) :
    ContinuousSMul Γ (TwoBoundaryModule hrs β) :=
  continuousSMul_iff_stabilizer_isOpen.2 fun x ↦ Subgroup.isOpen_mono (H₁ := β.ker)
    (fun g hg ↦ TwoBoundaryModule.ext <| by
      rw [TwoBoundaryModule.toSubgroup_smul, MonoidHom.mem_ker.1 hg, map_one, MulAut.one_apply]) hβ

/-- If `ker β` is open, the induced conjugation action of `Γ` on `TwoBoundaryQuotientModule` is
continuous for the discrete topology. -/
theorem continuousSMul_twoBoundaryQuotientModule (hβ : IsOpen (β.ker : Set Γ)) :
    ContinuousSMul Γ (TwoBoundaryQuotientModule hrs β) :=
  continuousSMul_iff_stabilizer_isOpen.2 fun x ↦ Subgroup.isOpen_mono (H₁ := β.ker)
    (fun g hg ↦ TwoBoundaryQuotientModule.ext <| by
      rw [TwoBoundaryQuotientModule.toQuotient_smul, MonoidHom.mem_ker.1 hg, map_one,
        MulAut.one_apply]) hβ

end ContinuousAction

/-! ### The twisted boundary short exact sequence -/

section Sequence

variable [TopologicalSpace R] [DiscreteTopology R] [DistribMulAction Γ R]
  (htriv : ∀ (g : Γ) (t : R), g • t = t)

/-- The underlying additive homomorphism of the inclusion `R → P_(r,s)`. -/
private noncomputable def twoBoundaryInclHom : R →+ TwoBoundaryModule hrs β :=
  have : NeZero n := ⟨by omega⟩
  (twoBoundaryModuleAddEquiv hrs β).toAddMonoidHom.comp
    ((cornerHom (R := R) (n := n)).codRestrict (twoBoundarySubgroup (R := R) n r s) fun t ↦
      superdiagonalSubgroup_le_twoBoundarySubgroup (R := R) (n := n) (r := r) (s := s)
        (center_eq_superdiagonalSubgroup (R := R) (n := n) ▸
          cornerHom_mem_center t)).toAdditiveRight

/-- The underlying additive homomorphism of the projection `P_(r,s) → P_(r,s)/Z`. -/
private noncomputable def twoBoundaryProjHom :
    TwoBoundaryModule hrs β →+ TwoBoundaryQuotientModule hrs β :=
  ((twoBoundaryQuotientModuleAddEquiv hrs β).symm.toAddMonoidHom.comp
    (QuotientGroup.mk' ((superdiagonalSubgroup (n := n + 1) n).subgroupOf
      (twoBoundarySubgroup (R := R) n r s))).toAdditive).comp
    (twoBoundaryModuleAddEquiv hrs β).symm.toAddMonoidHom

-- Unfolds the additive-wrapper and `toAdditive` compositions defining `twoBoundaryInclHom`.
omit [TopologicalSpace R] [DiscreteTopology R] [DistribMulAction Γ R] in
private theorem twoBoundaryInclHom_apply_val (t : R) :
    (twoBoundaryInclHom hrs β t).toSubgroup.val =
      have : NeZero n := ⟨by omega⟩
      cornerHom (Multiplicative.ofAdd t) := by
  unfold twoBoundaryInclHom twoBoundaryModuleAddEquiv
  rfl

-- Unfolds the additive-wrapper and `toAdditive` compositions defining `twoBoundaryProjHom`.
omit [TopologicalSpace R] [DiscreteTopology R] [DistribMulAction Γ R] in
private theorem twoBoundaryProjHom_apply_toQuotient (x : TwoBoundaryModule hrs β) :
    (twoBoundaryProjHom hrs β x).toQuotient = QuotientGroup.mk x.toSubgroup := by
  unfold twoBoundaryProjHom twoBoundaryModuleAddEquiv twoBoundaryQuotientModuleAddEquiv
  rfl

omit [TopologicalSpace R] [DiscreteTopology R] [DistribMulAction Γ R] in
private theorem twoBoundaryShortExact_exact (x : TwoBoundaryModule hrs β) :
    twoBoundaryProjHom hrs β x = 0 ↔ x ∈ Set.range (twoBoundaryInclHom hrs β) := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro hx
    have hx' : (QuotientGroup.mk x.toSubgroup :
        twoBoundarySubgroup (R := R) n r s ⧸
          (superdiagonalSubgroup (n := n + 1) n).subgroupOf (twoBoundarySubgroup n r s)) = 1 :=
      congrArg TwoBoundaryQuotientModule.toQuotient hx
    have hmem : x.toSubgroup.val ∈ Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R) := by
      rw [center_eq_superdiagonalSubgroup]; exact (QuotientGroup.eq_one_iff x.toSubgroup).1 hx'
    obtain ⟨t, ht⟩ := (range_cornerHom (R := R) (n := n)).symm ▸ hmem
    refine ⟨t.toAdd, TwoBoundaryModule.ext (Subtype.ext ?_)⟩
    simpa [twoBoundaryInclHom, twoBoundaryModuleAddEquiv, ofAdd_toAdd] using ht
  · rintro ⟨t, rfl⟩
    apply TwoBoundaryQuotientModule.ext
    apply (QuotientGroup.eq_one_iff _).2
    rw [Subgroup.mem_subgroupOf]
    exact center_eq_superdiagonalSubgroup (R := R) (n := n) ▸
      cornerHom_mem_center (Multiplicative.ofAdd t)

/-- **The twisted boundary short exact sequence** `0 → R → P_(r,s) → P_(r,s)/Z → 0` of discrete
`Γ`-modules attached to `β : Γ → Uₙ₊₁(R)/Z`, for `r + s < n`. -/
noncomputable def twoBoundaryShortExact (htriv : ∀ (g : Γ) (t : R), g • t = t) :
    DiscreteShortExact Γ R (TwoBoundaryModule hrs β) (TwoBoundaryQuotientModule hrs β) where
  incl := twoBoundaryInclHom hrs β
  proj := twoBoundaryProjHom hrs β
  incl_equivariant := fun g t ↦ by
    have : NeZero n := ⟨by omega⟩
    apply TwoBoundaryModule.ext
    apply Subtype.ext
    rw [htriv]
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (β g)
    rw [coe_smul_twoBoundaryModule_of_mk hrs β g _ hu, twoBoundaryInclHom_apply_val]
    rw [Subgroup.mem_center_iff.1 (cornerHom_mem_center (Multiplicative.ofAdd t)) u,
      mul_inv_cancel_right]
  proj_equivariant := fun g x ↦ by
    apply TwoBoundaryQuotientModule.ext
    rw [twoBoundaryProjHom_apply_toQuotient, TwoBoundaryQuotientModule.toQuotient_smul,
      twoBoundaryProjHom_apply_toQuotient, TwoBoundaryModule.toSubgroup_smul]
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (β g)
    rw [← hu, twoBoundaryQuotientConjHom_mk, twoBoundaryConjHom_mk]
  incl_injective := fun _ _ h ↦ by
    have : NeZero n := ⟨by omega⟩
    exact Multiplicative.ofAdd.injective (cornerHom_injective
      (congrArg (fun x : TwoBoundaryModule hrs β ↦ x.toSubgroup.val) h))
  proj_surjective := fun q ↦ by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective q.toQuotient
    exact ⟨TwoBoundaryModule.ofSubgroup x, TwoBoundaryQuotientModule.ext hx⟩
  exact := twoBoundaryShortExact_exact hrs β

/-- The inclusion of `twoBoundaryShortExact` sends `t : R` to the corner transvection `e₀ₙ(t)`. -/
@[simp]
theorem twoBoundaryShortExact_incl_val (t : R) :
    ((twoBoundaryShortExact hrs β htriv).incl t).toSubgroup.val =
      have : NeZero n := ⟨by omega⟩
      cornerHom (Multiplicative.ofAdd t) :=
  twoBoundaryInclHom_apply_val hrs β t

/-- The projection of `twoBoundaryShortExact` is the quotient map `P_(r,s) → P_(r,s)/Z`. -/
@[simp]
theorem twoBoundaryShortExact_proj_toQuotient (x : TwoBoundaryModule hrs β) :
    ((twoBoundaryShortExact hrs β htriv).proj x).toQuotient = QuotientGroup.mk x.toSubgroup :=
  twoBoundaryProjHom_apply_toQuotient hrs β x

private noncomputable def twoBoundaryAddSectionHom :
    TwoBoundaryQuotientModule hrs β →+ TwoBoundaryModule hrs β :=
  ((twoBoundaryModuleAddEquiv hrs β).toAddMonoidHom.comp
    ((twoBoundaryEquiv (R := R) hrs).symm.toAdditiveRight.toAddMonoidHom.comp
      (AddMonoidHom.inr R ((Fin s → R) × (Fin r → R))))).comp
    ((twoBoundaryQuotientEquiv (R := R) (n := n) (r := r) (s := s)
        (by omega) (by omega)).toAdditiveLeft.toAddMonoidHom.comp
      (twoBoundaryQuotientModuleAddEquiv hrs β).toAddMonoidHom)

omit [TopologicalSpace R] [DiscreteTopology R] [DistribMulAction Γ R] in
private theorem twoBoundaryAddSectionHom_toSubgroup (q : TwoBoundaryQuotientModule hrs β) :
    (twoBoundaryAddSectionHom hrs β q).toSubgroup =
      (twoBoundaryEquiv hrs).symm (Multiplicative.ofAdd (0,
        (twoBoundaryQuotientEquiv (R := R) (n := n) (r := r) (s := s)
          (by omega) (by omega) q.toQuotient).toAdd)) := by
  -- `twoBoundaryModuleAddEquiv` and `twoBoundaryQuotientModuleAddEquiv` are definitional
  -- additive wrappers around `ofSubgroup`/`toSubgroup` and `ofQuotient`/`toQuotient`.
  unfold twoBoundaryAddSectionHom twoBoundaryModuleAddEquiv twoBoundaryQuotientModuleAddEquiv
  rfl

/-- The canonical additive section of `twoBoundaryShortExact`, given by setting the corner entry
to zero. -/
noncomputable def twoBoundaryAddSection : (twoBoundaryShortExact hrs β htriv).AddSection where
  toAddMonoidHom := twoBoundaryAddSectionHom hrs β
  proj_apply' := fun q ↦ by
    apply TwoBoundaryQuotientModule.ext
    apply (twoBoundaryQuotientEquiv (R := R) (n := n) (r := r) (s := s)
      (by omega) (by omega)).injective
    rw [twoBoundaryShortExact_proj_toQuotient, twoBoundaryAddSectionHom_toSubgroup,
      twoBoundaryQuotientEquiv_mk, twoBoundaryEquiv_symm_apply]
    exact (twoBoundaryHom_twoBoundaryMk (R := R) (n := n) (r := r) (s := s)
      (by omega) (by omega) 0 _ _).trans (ofAdd_toAdd _)

instance : Nonempty (twoBoundaryShortExact hrs β htriv).AddSection :=
  ⟨twoBoundaryAddSection hrs β htriv⟩

/-- The underlying element of `P_(r,s)` produced by `twoBoundaryAddSection` is obtained by
inserting zero in the corner coordinate. -/
@[simp]
theorem twoBoundaryAddSection_toSubgroup (q : TwoBoundaryQuotientModule hrs β) :
    (twoBoundaryAddSection hrs β htriv q).toSubgroup =
      (twoBoundaryEquiv hrs).symm (Multiplicative.ofAdd (0,
        (twoBoundaryQuotientEquiv (R := R) (n := n) (r := r) (s := s)
          (by omega) (by omega) q.toQuotient).toAdd)) :=
  twoBoundaryAddSectionHom_toSubgroup hrs β q

/-- The canonical section `twoBoundaryAddSection` has corner entry zero. -/
@[simp]
theorem twoBoundaryAddSection_corner_eq_zero (q : TwoBoundaryQuotientModule hrs β) :
    (((twoBoundaryAddSection hrs β htriv q).toSubgroup.val : GL (Fin (n + 1)) R) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) R) 0 (Fin.last n) = 0 := by
  rw [twoBoundaryAddSection_toSubgroup, twoBoundaryEquiv_symm_apply]
  exact twoBoundaryMk_apply_zero_last (by omega : 0 < n) 0 _ _

/-- Any additive section of `twoBoundaryShortExact` whose values have zero corner entry equals
`twoBoundaryAddSection`. -/
theorem eq_twoBoundaryAddSection_of_corner_eq_zero
    (s₀ : (twoBoundaryShortExact hrs β htriv).AddSection)
    (hcorner : ∀ q : TwoBoundaryQuotientModule hrs β,
      (((s₀ q).toSubgroup.val : GL (Fin (n + 1)) R) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) R) 0 (Fin.last n) = 0) :
    s₀ = twoBoundaryAddSection hrs β htriv := by
  ext q : 2
  apply (twoBoundaryEquiv (R := R) hrs).injective
  refine Multiplicative.toAdd.injective (Prod.ext ?_ ?_)
  · simpa [toAdd_twoBoundaryEquiv_apply] using
      (hcorner q).trans (twoBoundaryAddSection_corner_eq_zero hrs β htriv q).symm
  · have hproj : ((twoBoundaryShortExact hrs β htriv).proj (s₀ q)).toQuotient =
        ((twoBoundaryShortExact hrs β htriv).proj
          (twoBoundaryAddSection hrs β htriv q)).toQuotient :=
      congrArg TwoBoundaryQuotientModule.toQuotient
        ((s₀.proj_apply q).trans ((twoBoundaryAddSection hrs β htriv).proj_apply q).symm)
    rw [twoBoundaryShortExact_proj_toQuotient, twoBoundaryShortExact_proj_toQuotient] at hproj
    have he := congrArg (fun z ↦ (twoBoundaryQuotientEquiv (R := R) (n := n) (r := r) (s := s)
      (by omega) (by omega) z).toAdd) hproj
    simpa [-twoBoundaryAddSection_toSubgroup, twoBoundaryQuotientEquiv_mk,
      toAdd_twoBoundaryEquiv_apply] using he

end Sequence

/-! ### Restriction compatibility -/

section Restriction

variable [TopologicalSpace R] [DiscreteTopology R] [DistribMulAction Γ R]
  (htriv : ∀ (g : Γ) (t : R), g • t = t) (H : Subgroup Γ)

/-- Restricting the action on `TwoBoundaryModule` to a subgroup `H ≤ Γ` identifies with the
module attached to `β|_H`. -/
def twoBoundaryModuleRestrictEquiv :
    TwoBoundaryModule hrs (β.comp H.subtype) ≃+ TwoBoundaryModule hrs β where
  toFun x := TwoBoundaryModule.ofSubgroup x.toSubgroup
  invFun x := TwoBoundaryModule.ofSubgroup x.toSubgroup
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

omit [TopologicalSpace R] [DiscreteTopology R] [DistribMulAction Γ R] in
/-- `twoBoundaryModuleRestrictEquiv` preserves the underlying element of `P_(r,s)`. -/
@[simp]
theorem toSubgroup_twoBoundaryModuleRestrictEquiv
    (x : TwoBoundaryModule hrs (β.comp H.subtype)) :
    (twoBoundaryModuleRestrictEquiv hrs β H x).toSubgroup = x.toSubgroup := by
  unfold twoBoundaryModuleRestrictEquiv
  rfl

omit [TopologicalSpace R] [DiscreteTopology R] [DistribMulAction Γ R] in
/-- `twoBoundaryModuleRestrictEquiv` is `H`-equivariant. -/
@[simp]
theorem twoBoundaryModuleRestrictEquiv_smul (h : H)
    (x : TwoBoundaryModule hrs (β.comp H.subtype)) :
    twoBoundaryModuleRestrictEquiv hrs β H (h • x) =
      (h : Γ) • twoBoundaryModuleRestrictEquiv hrs β H x :=
  TwoBoundaryModule.ext (by
    simp only [toSubgroup_twoBoundaryModuleRestrictEquiv, TwoBoundaryModule.toSubgroup_smul,
      MonoidHom.comp_apply, Subgroup.coe_subtype])

/-- Restricting the action on `TwoBoundaryQuotientModule` to a subgroup `H ≤ Γ` identifies with
the quotient module attached to `β|_H`. -/
def twoBoundaryQuotientModuleRestrictEquiv :
    TwoBoundaryQuotientModule hrs (β.comp H.subtype) ≃+ TwoBoundaryQuotientModule hrs β where
  toFun x := TwoBoundaryQuotientModule.ofQuotient x.toQuotient
  invFun x := TwoBoundaryQuotientModule.ofQuotient x.toQuotient
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

omit [TopologicalSpace R] [DiscreteTopology R] [DistribMulAction Γ R] in
/-- `twoBoundaryQuotientModuleRestrictEquiv` preserves the underlying element of `P_(r,s)/Z`. -/
@[simp]
theorem toQuotient_twoBoundaryQuotientModuleRestrictEquiv
    (x : TwoBoundaryQuotientModule hrs (β.comp H.subtype)) :
    (twoBoundaryQuotientModuleRestrictEquiv hrs β H x).toQuotient = x.toQuotient := by
  unfold twoBoundaryQuotientModuleRestrictEquiv
  rfl

omit [TopologicalSpace R] [DiscreteTopology R] [DistribMulAction Γ R] in
/-- `twoBoundaryQuotientModuleRestrictEquiv` is `H`-equivariant. -/
@[simp]
theorem twoBoundaryQuotientModuleRestrictEquiv_smul (h : H)
    (x : TwoBoundaryQuotientModule hrs (β.comp H.subtype)) :
    twoBoundaryQuotientModuleRestrictEquiv hrs β H (h • x) =
      (h : Γ) • twoBoundaryQuotientModuleRestrictEquiv hrs β H x :=
  TwoBoundaryQuotientModule.ext (by
    simp only [toQuotient_twoBoundaryQuotientModuleRestrictEquiv,
      TwoBoundaryQuotientModule.toQuotient_smul, MonoidHom.comp_apply, Subgroup.coe_subtype])

/-- The inclusion map of `twoBoundaryShortExact` commutes with restriction to `H ≤ Γ`. -/
@[simp]
theorem twoBoundaryModuleRestrictEquiv_incl (t : R) :
    twoBoundaryModuleRestrictEquiv hrs β H
      ((twoBoundaryShortExact hrs (β.comp H.subtype) (fun h a ↦ htriv h a)).incl t) =
      (twoBoundaryShortExact hrs β htriv).incl t := by
  apply TwoBoundaryModule.ext
  apply Subtype.ext
  simp only [toSubgroup_twoBoundaryModuleRestrictEquiv, twoBoundaryShortExact_incl_val]

/-- The projection map of `twoBoundaryShortExact` commutes with restriction to `H ≤ Γ`. -/
@[simp]
theorem twoBoundaryQuotientModuleRestrictEquiv_proj
    (x : TwoBoundaryModule hrs (β.comp H.subtype)) :
    twoBoundaryQuotientModuleRestrictEquiv hrs β H
      ((twoBoundaryShortExact hrs (β.comp H.subtype) (fun h a ↦ htriv h a)).proj x) =
      (twoBoundaryShortExact hrs β htriv).proj (twoBoundaryModuleRestrictEquiv hrs β H x) := by
  apply TwoBoundaryQuotientModule.ext
  simp only [toQuotient_twoBoundaryQuotientModuleRestrictEquiv,
    twoBoundaryShortExact_proj_toQuotient, toSubgroup_twoBoundaryModuleRestrictEquiv]

omit [TopologicalSpace R] [DiscreteTopology R] [DistribMulAction Γ R] in
/-- Restriction of pointwise homomorphisms `Hom_pt(P_(r,s)/Z, R) →+ Hom_pt(P_(r,s)/Z|_H, R)`
induced by `twoBoundaryQuotientModuleRestrictEquiv`. -/
noncomputable def twoBoundaryPointwiseHomRestrict :
    PointwiseHom Γ (TwoBoundaryQuotientModule hrs β) R →+
      PointwiseHom H (TwoBoundaryQuotientModule hrs (β.comp H.subtype)) R where
  toFun φ := PointwiseHom.of H
    ((PointwiseHom.toInternalHom φ).toAddMonoidHom.comp
      (twoBoundaryQuotientModuleRestrictEquiv hrs β H).toAddMonoidHom)
  map_zero' := PointwiseHom.ext fun _ ↦ by
    simp only [PointwiseHom.of_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      PointwiseHom.toInternalHom_apply, PointwiseHom.zero_apply]
  map_add' _ _ := PointwiseHom.ext fun _ ↦ by
    simp only [PointwiseHom.of_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      PointwiseHom.toInternalHom_apply, PointwiseHom.add_apply]

omit [TopologicalSpace R] [DiscreteTopology R] [DistribMulAction Γ R] in
/-- Evaluation formula for `twoBoundaryPointwiseHomRestrict`. -/
@[simp]
theorem twoBoundaryPointwiseHomRestrict_apply
    (φ : PointwiseHom Γ (TwoBoundaryQuotientModule hrs β) R)
    (q : TwoBoundaryQuotientModule hrs (β.comp H.subtype)) :
    twoBoundaryPointwiseHomRestrict hrs β H φ q =
      φ (twoBoundaryQuotientModuleRestrictEquiv hrs β H q) := by
  simp only [twoBoundaryPointwiseHomRestrict, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    PointwiseHom.of_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    PointwiseHom.toInternalHom_apply]

omit [DiscreteTopology R] [DistribMulAction Γ R] in
/-- `twoBoundaryPointwiseHomRestrict` is continuous. -/
theorem continuous_twoBoundaryPointwiseHomRestrict :
    Continuous (twoBoundaryPointwiseHomRestrict (R := R) hrs β H) :=
  PointwiseHom.continuous_iff.2 fun q ↦ by
    simpa only [twoBoundaryPointwiseHomRestrict_apply, id_eq] using
      (PointwiseHom.continuous_iff.1 (continuous_id :
        Continuous (id : PointwiseHom Γ (TwoBoundaryQuotientModule hrs β) R → _)))
        (twoBoundaryQuotientModuleRestrictEquiv hrs β H q)

omit [TopologicalSpace R] [DiscreteTopology R] in
/-- `twoBoundaryPointwiseHomRestrict` is `H`-equivariant. -/
theorem twoBoundaryPointwiseHomRestrict_smul (h : H)
    (φ : PointwiseHom Γ (TwoBoundaryQuotientModule hrs β) R) :
    twoBoundaryPointwiseHomRestrict hrs β H ((h : Γ) • φ) =
      h • twoBoundaryPointwiseHomRestrict hrs β H φ :=
  PointwiseHom.ext fun q ↦ by
    simp only [twoBoundaryPointwiseHomRestrict_apply, PointwiseHom.smul_apply,
      twoBoundaryQuotientModuleRestrictEquiv_smul, Subgroup.coe_inv, Subgroup.smul_def]

/-- **Restriction compatibility of the splitting class**: the splitting class of the twisted
boundary sequence attached to `β|_H` is the image of the splitting class attached to `β` under
restriction to `H` transported along `twoBoundaryPointwiseHomRestrict`. -/
theorem twoBoundaryShortExact_restrict_explicitSplittingClass
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [ContinuousSMul Γ R]
    (htriv : ∀ (g : Γ) (t : R), g • t = t)
    (hβ : IsOpen (β.ker : Set Γ)) :
    let _ := continuousSMul_twoBoundaryModule hrs β hβ
    let _ := continuousSMul_twoBoundaryQuotientModule hrs β hβ
    let hβH : IsOpen ((β.comp H.subtype).ker : Set H) := by
      rw [← MonoidHom.comap_ker]
      exact hβ.preimage continuous_subtypeVal
    let _ := continuousSMul_twoBoundaryModule hrs (β.comp H.subtype) hβH
    let _ := continuousSMul_twoBoundaryQuotientModule hrs (β.comp H.subtype) hβH
    (twoBoundaryShortExact hrs (β.comp H.subtype) (fun h t ↦ htriv h t)).explicitSplittingClass =
      explicitMap1 Γ (PointwiseHom Γ (TwoBoundaryQuotientModule hrs β) R)
        H (PointwiseHom H (TwoBoundaryQuotientModule hrs (β.comp H.subtype)) R)
        (ContinuousMonoidHom.subgroupSubtype H)
        (twoBoundaryPointwiseHomRestrict hrs β H)
        (continuous_twoBoundaryPointwiseHomRestrict hrs β H)
        (fun h φ ↦ by
          simpa only [ContinuousMonoidHom.subgroupSubtype_apply] using
            twoBoundaryPointwiseHomRestrict_smul hrs β H h φ)
        (twoBoundaryShortExact hrs β htriv).explicitSplittingClass := by
  let _ := continuousSMul_twoBoundaryModule hrs β hβ
  let _ := continuousSMul_twoBoundaryQuotientModule hrs β hβ
  let hβH : IsOpen ((β.comp H.subtype).ker : Set H) := by
    rw [← MonoidHom.comap_ker]
    exact hβ.preimage continuous_subtypeVal
  let _ := continuousSMul_twoBoundaryModule hrs (β.comp H.subtype) hβH
  let _ := continuousSMul_twoBoundaryQuotientModule hrs (β.comp H.subtype) hβH
  let S := twoBoundaryShortExact hrs β htriv
  let SH := twoBoundaryShortExact hrs (β.comp H.subtype) (fun h t ↦ htriv h t)
  let s₀ := twoBoundaryAddSection hrs β htriv
  let sH := twoBoundaryAddSection hrs (β.comp H.subtype) (fun h t ↦ htriv h t)
  dsimp only
  rw [SH.explicitSplittingClass_eq sH, S.explicitSplittingClass_eq s₀]
  refine Eq.trans ?_ (explicitMap1_mk Γ _ H _ _ _ _ _ ⟨S.splittingCocycle s₀, _⟩).symm
  refine congrArg (H1pi H _) (Subtype.ext (funext fun h ↦ PointwiseHom.ext fun q ↦ ?_))
  apply SH.incl_injective
  have hc : ((cocyclesMap1 Γ (PointwiseHom Γ (TwoBoundaryQuotientModule hrs β) R)
        H (PointwiseHom H (TwoBoundaryQuotientModule hrs (β.comp H.subtype)) R)
        (ContinuousMonoidHom.subgroupSubtype H)
        (twoBoundaryPointwiseHomRestrict hrs β H)
        (continuous_twoBoundaryPointwiseHomRestrict hrs β H)
        (fun h φ ↦ by
          simpa only [ContinuousMonoidHom.subgroupSubtype_apply] using
            twoBoundaryPointwiseHomRestrict_smul hrs β H h φ)
        ⟨S.splittingCocycle s₀, S.splittingCocycle_mem_Z1 s₀⟩ :
          H → PointwiseHom H (TwoBoundaryQuotientModule hrs (β.comp H.subtype)) R) h) q =
      S.splittingCocycle s₀ (h : Γ) (twoBoundaryQuotientModuleRestrictEquiv hrs β H q) := by
    rw [cocyclesMap1_apply, ContinuousMonoidHom.subgroupSubtype_apply,
      twoBoundaryPointwiseHomRestrict_apply]
  rw [hc]
  apply TwoBoundaryModule.ext
  apply Subtype.ext
  have h1 := congrArg (fun x ↦ x.toSubgroup.val) (SH.incl_splittingCocycle_apply sH h q)
  have h2 := congrArg (fun x ↦ x.toSubgroup.val)
    (S.incl_splittingCocycle_apply s₀ (h : Γ) (twoBoundaryQuotientModuleRestrictEquiv hrs β H q))
  rw [twoBoundaryShortExact_incl_val] at h1 h2 ⊢
  rw [twoBoundaryShortExact_incl_val]
  refine h1.trans (Eq.trans ?_ h2.symm)
  have hsec (q' : TwoBoundaryQuotientModule hrs (β.comp H.subtype)) :
      (sH q').toSubgroup = (s₀ (twoBoundaryQuotientModuleRestrictEquiv hrs β H q')).toSubgroup := by
    dsimp only [sH, s₀]
    rw [twoBoundaryAddSection_toSubgroup, twoBoundaryAddSection_toSubgroup,
      toQuotient_twoBoundaryQuotientModuleRestrictEquiv]
  simp only [TwoBoundaryModule.toSubgroup_sub, Subgroup.coe_mul, Subgroup.coe_inv,
    TwoBoundaryModule.toSubgroup_smul, MonoidHom.comp_apply, Subgroup.coe_subtype]
  rw [hsec, hsec, twoBoundaryQuotientModuleRestrictEquiv_smul, Subgroup.coe_inv]

end Restriction

end TwistedModules

/-! ### Lifting in the split and nonsplit cases -/

section Lifting

private theorem twoBoundary_incl_corner_eq {Γ : Type*} [Group Γ] {R : Type} [Ring R]
    [TopologicalSpace R] [DiscreteTopology R] {n r s : ℕ} [DistribMulAction Γ R]
    (hrs : r + s < n)
    (β : Γ →* upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R))
    (htriv : ∀ (g : Γ) (t : R), g • t = t) (b : TwoBoundaryModule hrs β)
    (h0 : (twoBoundaryShortExact hrs β htriv).proj b = 0) :
    (twoBoundaryShortExact hrs β htriv).incl
      (((b.toSubgroup.val : GL (Fin (n + 1)) R) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) R) 0 (Fin.last n)) = b := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨t, ht⟩ := ((twoBoundaryShortExact hrs β htriv).exact b).1 h0
  have h1 := congrArg (fun x : TwoBoundaryModule hrs β ↦
    ((x.toSubgroup.val : GL (Fin (n + 1)) R) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) R) 0 (Fin.last n)) ht
  have hincl_t : (((twoBoundaryShortExact hrs β htriv).incl t).toSubgroup.val :
      GL (Fin (n + 1)) R) 0 (Fin.last n) = t := by
    rw [twoBoundaryShortExact_incl_val, cornerHom_apply, coe_transvection_apply_same, toAdd_ofAdd]
  rwa [← (hincl_t.symm.trans h1)]

/-- Recover the boundary retraction `P →* Multiplicative (ZMod m)` and its equivariance from an
equivariant additive section of `twoBoundaryShortExact`. -/
private theorem exists_retraction_of_equivariantSection {Γ : Type*} [Group Γ] {m n r s : ℕ}
    (hrs' : r + s < n)
    [DistribMulAction Γ (ZMod m)]
    (htriv : ∀ (g : Γ) (t : ZMod m), g • t = t)
    (β : Γ →* upperUnitriangularGroup (Fin (n + 1)) (ZMod m) ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) (ZMod m)))
    (s₀ : (twoBoundaryShortExact hrs' β htriv).AddSection)
    (hs₀ : ∀ (g : Γ) (q : TwoBoundaryQuotientModule hrs' β), s₀ (g • q) = g • s₀ q) :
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
  have : NeZero n := ⟨by omega⟩
  let S := twoBoundaryShortExact hrs' β htriv
  let ret : TwoBoundaryModule hrs' β → ZMod m := fun b ↦
    ((b - s₀ (S.proj b)).toSubgroup.val : GL (Fin (n + 1)) (ZMod m)) 0 (Fin.last n)
  have hincl (b : TwoBoundaryModule hrs' β) : S.incl (ret b) = b - s₀ (S.proj b) :=
    twoBoundary_incl_corner_eq hrs' β htriv (b - s₀ (S.proj b)) (by simp [S])
  let f : twoBoundarySubgroup (R := ZMod m) n r s →* Multiplicative (ZMod m) :=
    { toFun := fun Q ↦ Multiplicative.ofAdd (ret (TwoBoundaryModule.ofSubgroup Q))
      map_one' := congrArg Multiplicative.ofAdd (S.incl_injective (by
        rw [hincl, TwoBoundaryModule.ofSubgroup_one, map_zero, map_zero, map_zero, sub_self]))
      map_mul' := fun Q Q' ↦ Multiplicative.toAdd.injective <| S.incl_injective <| by
        simp only [toAdd_mul, toAdd_ofAdd, map_add, hincl, TwoBoundaryModule.ofSubgroup_mul]
        abel }
  refine ⟨f, fun Q hQ ↦ ?_, fun g M hM Q hQ ↦ ?_⟩
  · obtain ⟨t, ht⟩ := (range_cornerHom (R := ZMod m) (n := n)).symm ▸ hQ
    have hQeq : TwoBoundaryModule.ofSubgroup (hrs := hrs') (β := β) Q = S.incl t.toAdd :=
      TwoBoundaryModule.ext (Subtype.ext (by
        rw [twoBoundaryShortExact_incl_val, ofAdd_toAdd]
        exact ht.symm))
    have ht_ret : ret (S.incl t.toAdd) = t.toAdd :=
      S.incl_injective (by rw [hincl, S.proj_incl, map_zero, sub_zero])
    calc (f Q).toAdd = t.toAdd := by rw [← ht_ret]; simp [f, hQeq]
      _ = _ := by rw [← ht, cornerHom_apply, coe_transvection_apply_same]
  · refine Multiplicative.toAdd.injective <| S.incl_injective ?_
    let b := TwoBoundaryModule.ofSubgroup (hrs := hrs') (β := β) ⟨Q, hQ⟩
    have hact : TwoBoundaryModule.ofSubgroup (hrs := hrs') (β := β)
        ⟨M * Q * M⁻¹, twoBoundarySubgroup_normal.conj_mem Q hQ M⟩ = g • b :=
      TwoBoundaryModule.ext
        (Subtype.ext (coe_smul_twoBoundaryModule_of_mk hrs' β g b hM).symm)
    have h1 : S.incl (ret (g • b)) = S.incl (ret b) := by
      rw [hincl, hincl, S.proj_equivariant, hs₀, ← smul_sub, ← hincl, ← S.incl_equivariant, htriv]
    have h2 : ret (TwoBoundaryModule.ofSubgroup (hrs := hrs') (β := β)
        ⟨M * Q * M⁻¹, twoBoundarySubgroup_normal.conj_mem Q hQ M⟩) = ret (g • b) :=
      congrArg ret hact
    exact (congrArg S.incl h2).trans h1

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

/-- **Refined lifting when the twisted boundary sequence splits.** For `R = ℤ/m` and
`r + s + 1 = n`, if the splitting class of `twoBoundaryShortExact` vanishes, then `β` lifts
directly to a continuous homomorphism `ρ' : Γ → Uₙ₊₁(ℤ/m)`. -/
theorem exists_lift_of_explicitSplittingClass_eq_zero {m n r s : ℕ}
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
    exists_retraction_of_equivariantSection hrs' htriv β s₀ hs₀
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
  have hsec : cornerSection (β g) * cornerSection (β h) =
      cornerHom (cornerFactorSet (β g, β h)) * cornerSection (β (g * h)) := by
    rw [β.map_mul]
    exact eq_mul_of_mul_inv_eq (cornerHom_cornerFactorSet (β g) (β h)).symm
  calc ((cHat g).val * cornerSection (β g)) * ((cHat h).val * cornerSection (β h))
      = ((cHat g).val * (cornerSection (β g) * (cHat h).val * (cornerSection (β g))⁻¹)) *
          (cornerSection (β g) * cornerSection (β h)) := by group
    _ = (cornerHom (Multiplicative.ofAdd (a (g, h))) * (cHat (g * h)).val) *
          (cornerHom (cornerFactorSet (β g, β h)) * cornerSection (β (g * h))) := by
        rw [hrearr, hAB, hsec]
    _ = cornerHom (Multiplicative.ofAdd (a (g, h) + (cornerFactorSet (β g, β h)).toAdd)) *
          ((cHat (g * h)).val * cornerSection (β (g * h))) := by
        rw [ofAdd_add, map_mul cornerHom, ofAdd_toAdd]
        have hch := hcomm (cornerFactorSet (β g, β h)) (cHat (g * h)).val
        calc (cornerHom (Multiplicative.ofAdd (a (g, h))) * (cHat (g * h)).val) *
              (cornerHom (cornerFactorSet (β g, β h)) * cornerSection (β (g * h)))
            = cornerHom (Multiplicative.ofAdd (a (g, h))) *
                ((cHat (g * h)).val * cornerHom (cornerFactorSet (β g, β h))) *
                cornerSection (β (g * h)) := by group
          _ = cornerHom (Multiplicative.ofAdd (a (g, h))) *
                cornerHom (cornerFactorSet (β g, β h)) *
                ((cHat (g * h)).val * cornerSection (β (g * h))) := by rw [hch]; group
          _ = _ := by rw [← map_mul]

/-- The connecting cocycle of a `1`-cocycle `f` into `P_(r,s)/Z` lifted via
`twoBoundaryAddSection`, together with its multiplicative form in `Uₙ₊₁(R)`. -/
private theorem exists_connecting_cocycle_of_Z1 {R : Type} [Ring R] [TopologicalSpace R]
    [DiscreteTopology R] [DistribMulAction Γ R] [ContinuousSMul Γ R] {n r s : ℕ}
    (hrs : r + s < n) (htriv : ∀ (g : Γ) (t : R), g • t = t)
    (β : Γ →* upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R))
    (hβ : IsOpen (β.ker : Set Γ))
    (f : let _ := continuousSMul_twoBoundaryQuotientModule hrs β hβ;
         Z1 Γ (TwoBoundaryQuotientModule hrs β)) :
    let _ := continuousSMul_twoBoundaryModule hrs β hβ
    let _ := continuousSMul_twoBoundaryQuotientModule hrs β hβ
    let cHat : Γ → twoBoundarySubgroup (R := R) n r s :=
      fun g ↦ (twoBoundaryAddSection hrs β htriv (f.val g)).toSubgroup
    ∃ a : Z2 Γ R,
      (twoBoundaryShortExact hrs β htriv).explicitDelta1 f = H2pi Γ R a ∧
      (have : NeZero n := ⟨by omega⟩
       ∀ g h : Γ, cornerHom (Multiplicative.ofAdd (a.val (g, h))) =
         (cornerSection (β g) * (cHat h).val * (cornerSection (β g))⁻¹) *
           (cHat (g * h)).val⁻¹ * (cHat g).val) := by
  have : NeZero n := ⟨by omega⟩
  let _ := continuousSMul_twoBoundaryModule hrs β hβ
  let _ := continuousSMul_twoBoundaryQuotientModule hrs β hβ
  let S := twoBoundaryShortExact hrs β htriv
  let s₀ := twoBoundaryAddSection hrs β htriv
  have hcont_e : Continuous (fun g : Γ ↦ s₀ (f.val g)) :=
    (continuous_of_discreteTopology (f := s₀)).comp (mem_Z1_iff.1 f.property).1
  obtain ⟨a, ha_spec, hδ⟩ := S.toTopological.exists_explicitDelta1_eq f hcont_e (by simp)
  refine ⟨a, by simpa using hδ, fun g h ↦ ?_⟩
  have hval := congrArg (fun x : TwoBoundaryModule hrs β ↦ x.toSubgroup.val)
    (by simpa only [d1_apply, DiscreteShortExact.toTopological_incl,
      DiscreteShortExact.inclDistribMulActionHom_apply] using ha_spec (g, h))
  rw [twoBoundaryShortExact_incl_val, TwoBoundaryModule.toSubgroup_add,
    TwoBoundaryModule.toSubgroup_sub, Subgroup.coe_mul, Subgroup.coe_mul,
    Subgroup.coe_inv] at hval
  rwa [coe_smul_twoBoundaryModule_of_mk hrs β g (s₀ (f.val h)) (mk_cornerSection (β g))] at hval

/-- **Obstruction cancellation through `P_(r,s)`.** For `r + s < n`, if `-β*u` lies in the image
of `δ¹ : H¹(Γ, P_(r,s)/Z) → H²(Γ, R)`, then `β` agrees modulo `P_(r,s)` with a continuous
homomorphism `ρ' : Γ → Uₙ₊₁(R)`. -/
theorem exists_twoBoundary_lift_of_neg_pullbackCornerExtensionClass_mem_range
    {R : Type} [Ring R] [TopologicalSpace R] [DiscreteTopology R]
    [DistribMulAction Γ R] [ContinuousSMul Γ R] {n r s : ℕ}
    (hrs : r + s < n) (htriv : ∀ (g : Γ) (t : R), g • t = t)
    (β : Γ →* upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R))
    (hβ : IsOpen (β.ker : Set Γ))
    (hmem :
      let _ := continuousSMul_twoBoundaryModule hrs β hβ;
      let _ := continuousSMul_twoBoundaryQuotientModule hrs β hβ;
      have : NeZero n := ⟨by omega⟩;
      -pullbackCornerExtensionClass htriv β hβ ∈
        Set.range (twoBoundaryShortExact hrs β htriv).explicitDelta1) :
    ∃ ρ' : Γ →* upperUnitriangularGroup (Fin (n + 1)) R,
      IsOpen (ρ'.ker : Set Γ) ∧
        ∀ g : Γ, ∃ x : upperUnitriangularGroup (Fin (n + 1)) R,
          IsTwoBoundary n r s
              ((x : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) ∧
            (QuotientGroup.mk (ρ' g * x) : upperUnitriangularGroup (Fin (n + 1)) R ⧸
              Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) = β g := by
  have : NeZero n := ⟨by omega⟩
  let _ := continuousSMul_twoBoundaryModule hrs β hβ
  let _ := continuousSMul_twoBoundaryQuotientModule hrs β hβ
  obtain ⟨c, hc⟩ := hmem
  induction c using QuotientAddGroup.induction_on with
  | _ f =>
    let cHat : Γ → twoBoundarySubgroup (R := R) n r s :=
      fun g ↦ (twoBoundaryAddSection hrs β htriv (f.val g)).toSubgroup
    have hcont_c : Continuous cHat :=
      (continuous_of_discreteTopology (f := fun q ↦
        (twoBoundaryAddSection hrs β htriv q).toSubgroup)).comp (mem_Z1_iff.1 f.property).1
    obtain ⟨a, hδa, ha_group⟩ := exists_connecting_cocycle_of_Z1 hrs htriv β hβ f
    have hδ : H2pi Γ R a = -pullbackCornerExtensionClass htriv β hβ := hδa.symm.trans hc
    rw [pullbackCornerExtensionClass_eq_H2pi, eq_neg_iff_add_eq_zero, ← map_add] at hδ
    have hdef (g h : Γ) :
        cornerHom (Multiplicative.ofAdd (a.val (g, h) + (cornerFactorSet (β g, β h)).toAdd)) =
          ((cHat g).val * cornerSection (β g)) * ((cHat h).val * cornerSection (β h)) *
            ((cHat (g * h)).val * cornerSection (β (g * h)))⁻¹ :=
      eq_mul_inv_of_mul_eq (mul_twoBoundaryLift_eq hrs ha_group g h).symm
    obtain ⟨ξ, ρ', hξcont, hρ'⟩ := exists_central_mul_hom_of_H2pi_eq_zero htriv hdef hδ
    have hρ'open : IsOpen (ρ'.ker : Set Γ) :=
      ρ'.isOpen_ker_of_discrete_coordinate hξcont
        ((hcont_c.isOpen_preimage {cHat 1} (isOpen_discrete _)).inter hβ)
        ⟨rfl, one_mem _⟩ fun g ⟨hcg, hβg⟩ hξg ↦ by
          rw [hρ' g, hρ' 1, hξg, hcg, MonoidHom.mem_ker.1 hβg, β.map_one]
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

/-- Any direct continuous lift `ρ' : Γ → Uₙ₊₁(R)` of `ρ : Γ → Uₙ₊₁(R)/Z` is in particular a lift
modulo `P_(r,s)` (taking the correction `x = 1`). -/
theorem exists_twoBoundary_lift_of_lift
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {R : Type*} [Ring R] {n r s : ℕ}
    {ρ : Γ →* upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)}
    {ρ' : Γ →* upperUnitriangularGroup (Fin (n + 1)) R}
    (hρ' : IsOpen (ρ'.ker : Set Γ))
    (hcomp : (QuotientGroup.mk' _).comp ρ' = ρ) :
    ∃ ρ'' : Γ →* upperUnitriangularGroup (Fin (n + 1)) R,
      IsOpen (ρ''.ker : Set Γ) ∧
        ∀ g : Γ, ∃ x : upperUnitriangularGroup (Fin (n + 1)) R,
          IsTwoBoundary n r s
              ((x : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) ∧
            (QuotientGroup.mk (ρ'' g * x) : upperUnitriangularGroup (Fin (n + 1)) R ⧸
              Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) = ρ g :=
  ⟨ρ', hρ', fun g ↦ ⟨1, mem_twoBoundarySubgroup_iff.1 (one_mem _),
    by simpa using congrFun (congrArg DFunLike.coe hcomp) g⟩⟩

/-- The trivial homomorphism `ρ = 1` lifts modulo `P_(r,s)` (taking `ρ' = 1` and `x = 1`). -/
theorem exists_twoBoundary_lift_of_trivial_hom
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {R : Type*} [Ring R] {n r s : ℕ}
    (ρ : Γ →* upperUnitriangularGroup (Fin (n + 1)) R ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R))
    (h1 : ∀ g : Γ, ρ g = 1) :
    ∃ ρ' : Γ →* upperUnitriangularGroup (Fin (n + 1)) R,
      IsOpen (ρ'.ker : Set Γ) ∧
        ∀ g : Γ, ∃ x : upperUnitriangularGroup (Fin (n + 1)) R,
          IsTwoBoundary n r s
              ((x : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) ∧
            (QuotientGroup.mk (ρ' g * x) : upperUnitriangularGroup (Fin (n + 1)) R ⧸
              Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) R)) = ρ g :=
  exists_twoBoundary_lift_of_lift (ρ' := 1) (by simp) (MonoidHom.ext fun g ↦ by simp [h1 g])

/-- **Refined lifting from degree-one duality.** Over `𝔽_p` (`p` prime) with `r + s + 1 = n`,
for a continuous homomorphism `β : Γ → Uₙ₊₁(𝔽_p)/Z`, if Tate's degree-one duality map
`dualityMap1 Γ (P_(r,s)/Z) 𝔽_p` is surjective for the conjugation action induced by `β` on
`P_(r,s)/Z`, then `β` agrees modulo `P_(r,s)` with a continuous homomorphism `ρ' : Γ → Uₙ₊₁(𝔽_p)`. -/
theorem exists_twoBoundary_lift_of_surjective_dualityMap1 {p n r s : ℕ} [Fact p.Prime]
    (hrs : r + s + 1 = n)
    [DistribMulAction Γ (ZMod p)] [ContinuousSMul Γ (ZMod p)]
    (htriv : ∀ (g : Γ) (t : ZMod p), g • t = t)
    (β : Γ →* upperUnitriangularGroup (Fin (n + 1)) (ZMod p) ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) (ZMod p)))
    (hβ : IsOpen (β.ker : Set Γ))
    (hsurj :
      let _ := continuousSMul_twoBoundaryQuotientModule (by omega : r + s < n) β hβ
      Function.Surjective
        (dualityMap1 Γ (TwoBoundaryQuotientModule (by omega : r + s < n) β) (ZMod p))) :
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
    exact exists_twoBoundary_lift_of_lift hρ' hcomp
  · have hδsurj := S.explicitDelta1_surjective_of_surjective_dualityMap1
      (ZModModule.char_nsmul_eq_zero p) hsurj hγ
    exact exists_twoBoundary_lift_of_neg_pullbackCornerExtensionClass_mem_range hrs' htriv β hβ
      (hδsurj _)

end Lifting

end TauCeti.ContCohomology
