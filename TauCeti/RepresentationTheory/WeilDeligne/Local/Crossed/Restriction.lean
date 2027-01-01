/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Restriction
public import TauCeti.RepresentationTheory.WeilDeligne.Local.Crossed.Pure
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SplitExtension.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.NilpotentCone.Exponential

/-!
# Restriction of Weil–Deligne parameters for an L-group, and purity

Let `K` be a nonarchimedean local field with residue field of order `q`, and let the Weil group
`W_K` act on an affine group `G = Spec H` over a field `E` of characteristic zero through a
homomorphism `η : W_K → Q` and an action `ρ` of `Q`. Let `(c, N)` be a Weil–Deligne parameter for
the L-group of `G` (`TauCeti.LocalCrossedWeilDeligneParameter`). On a subgroup `W'` of `W_K` that
acts trivially on `G`, the crossed cocycle `c` is a homomorphism, so `(c|_{W'}, N)` is a
Weil–Deligne parameter with values in the affine group `G` itself
(`TauCeti.GroupWeilDeligneParameter`). An example of `W'` is the Weil group of a finite extension of
`K` that acts trivially on `G`. This file defines this restriction, along any homomorphism
`ι : W' → W_K` that multiplies degrees by `f`; it is a parameter for `q ^ f`.

**Purity is invariant under this restriction** if `f ≠ 0` and `W'` contains a geometric Frobenius
lift. By definition `(c, N)` is pure if its composites
with the representations of the affine group `G ⋊ Q` are pure of weight `0`. The restriction to `W'`
is pure if this holds for the representations of `G`. Such a representation need not extend to
`G ⋊ Q`, but it is a quotient of the restriction of an induced one. There are two consequences.

* Purity is tested on one nonzero power of a Frobenius lift that acts trivially on `G` and, if `G`
  is linearly reductive, on one faithful representation of `G`.
* Purity does not depend on the finite quotient `Q` of `W_K` that is used to define it.

## Main definitions

* `TauCeti.LocalCrossedWeilDeligneParameter.restrict`: the restriction, with values in `G`.
* `TauCeti.LocalCrossedWeilDeligneParameter.restrictAdjointCompIso`: the restriction of the adjoint
  composite is the adjoint composite of the restriction.

## Main results

* `TauCeti.LocalCrossedWeilDeligneParameter.restrict_smul`: gauge restricts to conjugation.
* `TauCeti.LocalCrossedWeilDeligneParameter.restrict_congrAction`: the restriction does not depend
  on `Q`.
* `TauCeti.LocalCrossedWeilDeligneParameter.isPure_restrict_iff`: a parameter is pure exactly when
  its restriction is, if `f ≠ 0` and `W'` contains a geometric Frobenius lift.
* `TauCeti.LocalCrossedWeilDeligneParameter.isPure_adjointComp_restrict_iff`: the same for purity of
  the adjoint composite.
* `TauCeti.LocalCrossedWeilDeligneParameter.isPure_iff_isPure_restrict_zpowersHom` and
  `TauCeti.LocalCrossedWeilDeligneParameter.isPure_iff_of_isFaithful`: purity is tested on one
  nonzero power of a Frobenius lift that acts trivially on `G` and, if `G` is linearly reductive, on
  one faithful representation of `G`.
* `TauCeti.LocalCrossedWeilDeligneParameter.isPure_congrAction_iff`: **independence of the finite
  quotient**.

## References

* A. Borel, *Automorphic L-functions*, in *Automorphic forms, representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2 (1979), §§2 and 8.
* W. T. Gan, M. Harris, W. Sawin, *Local parameters of supercuspidal representations*, §3.1.
* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.3, Definition 2.6.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.3–I.3.4, for induction.
-/

public section

noncomputable section

open CategoryTheory WithConv
open _root_.ValuativeRel
open scoped TensorProduct

namespace TauCeti.LocalCrossedWeilDeligneParameter

open ClassFieldTheory ConstantGroup GaloisRep _root_.TauCeti.CommHopfAlgCat

universe u

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {E : Type u} [Field E] [CharZero E]
  {H : _root_.CommHopfAlgCat.{u} E} [Module.Finite E (Bialgebra.CotangentSpace E H)]

section Restrict

variable {Q : Type*} [Group Q] [TopologicalSpace Q]
  {ρ : Q →* Aut H} {η : WeilGroup K →ₜ* Q} {W' : Type*} [Group W'] [TopologicalSpace W']
  {deg' : W' →* Multiplicative ℤ}

/-- **The restriction of a parameter for an L-group to a group that acts trivially.** Let
`ι : W' → W_K` be a continuous homomorphism with `deg (ι w) = f · deg' w`, such that `W'` acts
trivially on `Spec H`. The restriction of `(c, N)` along `ι` is the parameter `(c ∘ ι, N)` for `W'`
with values in the affine group `Spec H`, with `q ^ f` in place of `q`. -/
def restrict (ι : W' →* WeilGroup K) (hι : Continuous ι) (f : ℕ)
    (hf : ∀ w, (weilDegree K (ι w)).toAdd = f * (deg' w).toAdd) (hρ : ∀ w, ρ (η (ι w)) = 1)
    (D : LocalCrossedWeilDeligneParameter K ρ η E) :
    GroupWeilDeligneParameter E W' H deg' (Nat.card 𝓀[K] ^ f) where
  φ := CrossedCocycle.equivMonoidHom <| D.cocycle.comapOfEq ι <| MonoidHom.ext fun w ↦ by
    ext1 x
    simp [pointsAction_apply, hρ]
  isOpen_ker := by
    obtain ⟨U, hU⟩ := D.exists_openSubgroup
    have hker : IsOpen (D.cocycle.ker : Set (WeilGroup K)) :=
      Subgroup.isOpen_mono (H₁ := U.toSubgroup)
        (fun w hw ↦ CrossedCocycle.mem_ker.mpr (hU w hw)) U.isOpen
    convert hker.preimage hι
    ext w
    simp
  N := Derivation.tangentScalarExtensionEquiv D.monodromy
  exists_iterate_N :=
    exists_iterate_leftInvariantDerivation_tangentScalarExtensionEquiv_eq_zero D.monodromy_mem
  adDerivation_N w := by
    have h := D.apply_monodromy (ι w)
    rw [semidirectAdjoint_eq_endOfPoint (by simpa using hρ w)] at h
    rw [Derivation.adDerivation_pointsMulEquiv_symm_tangentScalarExtensionEquiv]
    rw [CrossedCocycle.left_toSemidirectHom, weilUnramifiedHom_apply,
      coe_residueCardUnit_zpow K E E E, Algebra.algebraMap_self_apply] at h
    rw [CrossedCocycle.equivMonoidHom_apply, CrossedCocycle.comapOfEq_apply, h, map_smul, hf,
      Nat.cast_pow, zpow_mul, zpow_natCast]

variable {ι : W' →* WeilGroup K} {hι : Continuous ι} {f : ℕ}
  {hf : ∀ w, (weilDegree K (ι w)).toAdd = f * (deg' w).toAdd} {hρ : ∀ w, ρ (η (ι w)) = 1}
  (D : LocalCrossedWeilDeligneParameter K ρ η E)

/-- The homomorphism of the restriction is the restriction of the cocycle. -/
@[simp]
theorem restrict_φ_apply (w : W') : (D.restrict ι hι f hf hρ).φ w = D.cocycle (ι w) := by
  rw [restrict, CrossedCocycle.equivMonoidHom_apply, CrossedCocycle.comapOfEq_apply]

/-- The monodromy of the restriction is `N`, as a tangent vector of `Spec H` at the identity. -/
@[simp]
theorem restrict_N :
    (D.restrict ι hι f hf hρ).N = Derivation.tangentScalarExtensionEquiv D.monodromy :=
  (rfl)

/-- **Gauge restricts to conjugation.** -/
@[simp]
theorem restrict_smul [DiscreteTopology Q] [SeparatelyContinuousMul W'] (g : WithConv (H →ₐ[E] E)) :
    (g • D).restrict ι hι f hf hρ = (D.restrict ι hι f hf hρ).conj g := by
  refine GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) ?_
  · have h1 : pointsAction ρ E (η (ι w)) = 1 := ker_le_ker_pointsAction ρ E (hρ w)
    simp [CrossedCocycle.smul_apply, h1]
  · rw [restrict_N, GroupWeilDeligneParameter.conj_N, restrict_N, monodromy_smul,
      Derivation.adDerivation_pointsMulEquiv_symm_tangentScalarExtensionEquiv]

/-- The restriction does not depend on the group `Q` through which `W_K` acts on `Spec H`. -/
@[simp]
theorem restrict_congrAction {Q' : Type*} [Group Q'] [TopologicalSpace Q'] {ρ' : Q' →* Aut H}
    {η' : WeilGroup K →ₜ* Q'} (h : ∀ w, ρ' (η' w) = ρ (η w)) (hρ' : ∀ w, ρ' (η' (ι w)) = 1) :
    (congrAction h D).restrict ι hι f hf hρ' =
      D.restrict ι hι f hf fun w ↦ (h _).symm.trans (hρ' w) := by
  refine GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) ?_
  · rw [restrict_φ_apply, restrict_φ_apply, cocycle_congrAction_apply]
  · rw [restrict_N, restrict_N, monodromy_congrAction]

end Restrict

section FiniteForm

variable {Q : Type u} [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
  {ρ : Q →* Aut H} {η : WeilGroup K →ₜ* Q} {D : LocalCrossedWeilDeligneParameter K ρ η E}
  {W' : Type*} [Group W'] [TopologicalSpace W'] [SeparatelyContinuousMul W']
  {deg' : W' →* Multiplicative ℤ} {ι : W' →* WeilGroup K} {hι : Continuous ι} {f : ℕ}
  {hf : ∀ w, (weilDegree K (ι w)).toAdd = f * (deg' w).toAdd} {hρ : ∀ w, ρ (η (ι w)) = 1}

/-- The restriction with values in `Spec H` is pure exactly when the restriction of the finite form,
with values in `Spec H ⋊ Q`, is. The two parameters agree on the powers of a Frobenius lift that map
trivially to `Q`, and `Spec H` has finite index in `Spec H ⋊ Q`. -/
theorem isPure_restrict_iff_isPure_restrict_toFiniteForm :
    (D.restrict ι hι f hf hρ).IsPure ↔ (D.toFiniteForm.restrict ι hι f hf).IsPure := by
  have hn : Nat.card Q ≠ 0 := Nat.card_pos.ne'
  rw [GroupWeilDeligneParameter.isPure_iff_forall_restrict_zpowersHom hn,
    GroupWeilDeligneParameter.isPure_iff_forall_restrict_zpowersHom hn]
  refine forall₂_congr fun Φ hΦ ↦ ?_
  rw [← GroupWeilDeligneParameter.isPure_map_iff_of_isRightTransversal
    (isRightTransversal_coordinateInl ρ)]
  refine iff_of_eq <| congrArg _ <| GroupWeilDeligneParameter.ext (MonoidHom.ext fun z ↦ ?_) ?_
  · have hη : η (ι (zpowersHom W' (Φ ^ Nat.card Q) z)) = 1 := by
      rw [zpowersHom_apply, map_zpow, map_pow, map_zpow, map_pow, pow_card_eq_one', one_zpow]
    simp only [GroupWeilDeligneParameter.map_φ, GroupWeilDeligneParameter.restrict_φ_apply,
      restrict_φ_apply, D.toFiniteForm_φ_of_apply_eq_one hη]
  · simp only [GroupWeilDeligneParameter.map_N, GroupWeilDeligneParameter.restrict_N, restrict_N,
      toFiniteForm_N, semidirectLieEquiv_apply]

/-- **Purity is invariant under restriction.** Let `ι : W' → W_K` multiply degrees by `f ≠ 0`, let
`W'` act trivially on `Spec H` and contain a geometric Frobenius lift. Then a parameter for the
L-group of `Spec H` is pure exactly when its restriction, with values in `Spec H`, is. The group
`Spec H` need not be linearly reductive. -/
theorem isPure_restrict_iff (hf0 : f ≠ 0) {Φ' : W'} (hΦ' : deg' Φ' = Multiplicative.ofAdd (-1)) :
    (D.restrict ι hι f hf hρ).IsPure ↔ D.IsPure := by
  obtain ⟨Φ, hΦ⟩ := surjective_weilDegree K (Multiplicative.ofAdd (-1))
  rw [isPure_restrict_iff_isPure_restrict_toFiniteForm, isPure_def]
  exact GroupWeilDeligneParameter.isPure_restrict_iff
    (finite_image_ker_weilDegree _ D.toFiniteForm.isOpen_ker) hΦ hf0 hΦ'

/-- **Purity is tested on one power of Frobenius.** Let `Φ` be a geometric Frobenius lift and let
`n ≠ 0` be such that `Φ ^ n` acts trivially on `Spec H`. A parameter is pure exactly when its
restriction to `ℤ` along `m ↦ Φ ^ (n m)`, a parameter with values in `Spec H`, is pure. The
generator `1` of `ℤ` has degree `-1`. -/
theorem isPure_iff_isPure_restrict_zpowersHom {Φ : WeilGroup K}
    (hΦ : weilDegree K Φ = Multiplicative.ofAdd (-1)) {n : ℕ} (hn : n ≠ 0)
    (h : ρ (η (Φ ^ n)) = 1) :
    D.IsPure ↔ (D.restrict (deg' := zpowersHom _ (Multiplicative.ofAdd (-1)))
      (zpowersHom _ (Φ ^ n)) continuous_of_discreteTopology n (fun m ↦ by simp [hΦ, mul_comm])
      fun m ↦ by rw [zpowersHom_apply, map_zpow, map_zpow, h, one_zpow]).IsPure :=
  (isPure_restrict_iff hn (Φ' := Multiplicative.ofAdd 1) (by simp)).symm

/-- **Purity is tested on one faithful representation of the dual group.** Let `Spec H` be linearly
reductive and let `V` be a faithful finite-dimensional representation of `Spec H`. It need not
extend to `Spec H ⋊ Q`. Let `ι : W' → W_K` multiply degrees by `f ≠ 0`, let `W'` act trivially on
`Spec H` and contain a geometric Frobenius lift. Then a parameter is pure exactly when the composite
with `V` of its restriction along `ι` is pure of weight `0`. -/
theorem isPure_iff_of_isFaithful (hH : Coalgebra.IsLinearlyReductive.{u, u, u} E H) {V : Type u}
    [AddCommGroup V] [Module E V] [Comodule E H V] [FiniteDimensional E V]
    (hV : Comodule.IsFaithful (k := E) (H := H) (V := V)) (hf0 : f ≠ 0) {Φ' : W'}
    (hΦ' : deg' Φ' = Multiplicative.ofAdd (-1)) :
    D.IsPure ↔ ((D.restrict ι hι f hf hρ).algebraicComp V).IsPure 0 := by
  rw [← isPure_restrict_iff hf0 hΦ', GroupWeilDeligneParameter.isPure_iff_of_isFaithful hH
    (Nat.one_lt_pow hf0 Finite.one_lt_card) hV]

variable (D) in
/-- **The adjoint composite commutes with restriction**: the identification of `E ⊗ 𝔤` with `𝔤` is
an isomorphism from the restriction of the adjoint composite of `D` to the adjoint composite of the
restriction of `D`. -/
def restrictAdjointCompIso : WeilDeligneParameter.Iso (D.adjointComp.restrict ι hι f hf)
    (D.restrict ι hι f hf hρ).adjointComp where
  toLinearEquiv := TensorProduct.lid E _
  isIntertwining' w := LinearMap.ext fun z ↦ by
    let _ := Derivation.adjointComodule (R := E) (H := H)
    obtain ⟨x, rfl⟩ := (TensorProduct.lid E _).symm.surjective z
    have hr : D.adjointComp.r (ι w) = Comodule.endOfPoint _ (D.cocycle (ι w)).ofConv := by
      rw [adjointComp_r_apply, semidirectAdjoint_eq_endOfPoint (by simpa using hρ w),
        CrossedCocycle.left_toSemidirectHom]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, WeilDeligneParameter.restrict_r_apply, hr,
      GroupWeilDeligneParameter.adjointComp_r_apply, restrict_φ_apply,
      Comodule.basePointsRepresentation_apply, TensorProduct.lid_symm_apply]
  comp_N := TensorProduct.ext' fun a x ↦ by
    obtain ⟨y, hy⟩ : ∃ y, D.monodromy = 1 ⊗ₜ y := ⟨TensorProduct.lid E _ D.monodromy, by
      rw [← TensorProduct.lid_symm_apply, LinearEquiv.symm_apply_apply]⟩
    have hN : Derivation.cotangentDualLieEquiv.symm (D.restrict ι hι f hf hρ).N = y := by
      rw [LieEquiv.symm_apply_eq, restrict_N, hy, Derivation.cotangentDualLieEquiv_apply,
        Derivation.tangentScalarExtensionEquiv_one_tmul_self]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      WeilDeligneParameter.restrict_N]
    calc TensorProduct.lid E _ (D.adjointComp.N (a ⊗ₜ x))
        = TensorProduct.lid E _ ⁅(1 : E) ⊗ₜ[E] y, a ⊗ₜ[E] x⁆ := by rw [adjointComp_N_apply, hy]
      _ = ⁅y, a • x⁆ := by simp
      _ = (D.restrict ι hι f hf hρ).adjointComp.N (TensorProduct.lid E _ (a ⊗ₜ x)) := by
        rw [GroupWeilDeligneParameter.adjointComp_N_apply, hN, TensorProduct.lid_tmul]

variable (D) in
/-- The comparison is the identification of `E ⊗ 𝔤` with `𝔤`. -/
@[simp]
theorem restrictAdjointCompIso_apply (z : E ⊗[E] Module.Dual E (Bialgebra.CotangentSpace E H)) :
    D.restrictAdjointCompIso (hι := hι) (hf := hf) (hρ := hρ) z = TensorProduct.lid E _ z :=
  (rfl)

variable (D) in
/-- The inverse of the comparison sends `x` to `1 ⊗ x`. -/
@[simp]
theorem restrictAdjointCompIso_symm_apply (x : Module.Dual E (Bialgebra.CotangentSpace E H)) :
    (D.restrictAdjointCompIso (hι := hι) (hf := hf) (hρ := hρ)).symm x = 1 ⊗ₜ x := by
  refine EquivLike.injective (D.restrictAdjointCompIso (hι := hι) (hf := hf) (hρ := hρ)) ?_
  rw [WeilDeligneParameter.Iso.apply_symm_apply, restrictAdjointCompIso_apply,
    TensorProduct.lid_tmul, one_smul]

/-- **Purity of the adjoint composite is invariant under restriction.** Let `ι : W' → W_K` multiply
degrees by `f ≠ 0`, let `W'` act trivially on `Spec H` and contain a geometric Frobenius lift. Then
the adjoint composite of a parameter is pure of weight `n` exactly when that of its restriction
is. -/
theorem isPure_adjointComp_restrict_iff {n : ℤ} (hf0 : f ≠ 0) {Φ' : W'}
    (hΦ' : deg' Φ' = Multiplicative.ofAdd (-1)) :
    (D.restrict ι hι f hf hρ).adjointComp.IsPure n ↔ D.adjointComp.IsPure n := by
  obtain ⟨Φ, hΦ⟩ := surjective_weilDegree K (Multiplicative.ofAdd (-1))
  rw [← D.restrictAdjointCompIso.isPure_iff, WeilDeligneParameter.isPure_restrict_iff
    (finite_image_ker_weilDegree _ D.adjointComp.isOpen_ker) hΦ hf0 hΦ']

end FiniteForm

/-! ### Independence of the acting group -/

section CongrAction

variable {Q : Type u} [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
  {Q' : Type u} [Group Q'] [Finite Q'] [TopologicalSpace Q'] [DiscreteTopology Q']
  {ρ : Q →* Aut H} {η : WeilGroup K →ₜ* Q} {ρ' : Q' →* Aut H} {η' : WeilGroup K →ₜ* Q'}
  {D : LocalCrossedWeilDeligneParameter K ρ η E}

/-- **Purity does not depend on the finite quotient** of `W_K` that is used to define the L-group:
it depends only on the action of `W_K` on `Spec H`, the cocycle and the monodromy. -/
@[simp]
theorem isPure_congrAction_iff (h : ∀ w, ρ' (η' w) = ρ (η w)) :
    (congrAction h D).IsPure ↔ D.IsPure := by
  obtain ⟨Φ, hΦ⟩ := surjective_weilDegree K (Multiplicative.ofAdd (-1))
  have hn : Nat.card Q ≠ 0 := Nat.card_pos.ne'
  have h1 : ρ (η (Φ ^ Nat.card Q)) = 1 := by rw [map_pow, pow_card_eq_one', map_one]
  rw [isPure_iff_isPure_restrict_zpowersHom hΦ hn h1,
    isPure_iff_isPure_restrict_zpowersHom hΦ hn ((h _).trans h1), restrict_congrAction]

end CongrAction

end TauCeti.LocalCrossedWeilDeligneParameter
