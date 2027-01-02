/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.LocallyConstant
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Basic
public import TauCeti.RepresentationTheory.WeilDeligne.Local.Crossed.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.NilpotentCone.Exponential

/-!
# The finite form of a Weil–Deligne parameter with values in an L-group

Let `K` be a nonarchimedean local field with residue field of order `q`, and let `G = Spec H` be an
affine group over a field `E` of characteristic zero, for example the dual group of a reductive
group over `K`. Let the Weil group `W_K` act on `G` through a continuous homomorphism `η : W_K → Q`
to a finite discrete group `Q`, which acts on `G` by `ρ`. A Weil–Deligne parameter for the L-group
`G ⋊ W_K` is a pair `(c, N)` of a crossed cocycle `c : W_K → G(E)` and a nilpotent element `N` of
the Lie algebra of `G` (`TauCeti.LocalCrossedWeilDeligneParameter`).

The semidirect product `G ⋊ Q` is an affine group, the *finite form* of the L-group. A pair `(c, N)`
gives the Weil–Deligne parameter `(w ↦ (c w, η w), N)` with values in this affine group, in the
sense of `TauCeti.GroupWeilDeligneParameter`: since `Q` is finite, `G` and `G ⋊ Q` have the same Lie
algebra. This file proves that these are exactly the parameters with values in `G ⋊ Q` whose
projection to `Q` is `η`, and that the gauge action of `G(E)` is conjugation by the points of the
normal subgroup `G` of `G ⋊ Q`. So the notions and theorems for parameters with values in an affine
group apply to L-groups.

## Main definitions

* `TauCeti.LocalCrossedWeilDeligneParameter.toFiniteForm`: the parameter with values in `G ⋊ Q`.
* `TauCeti.LocalCrossedWeilDeligneParameter.finiteFormEquiv`: **the equivalence** with the
  parameters with values in `G ⋊ Q` whose projection to `Q` is `η`.

## Main results

* `TauCeti.LocalCrossedWeilDeligneParameter.toFiniteForm_smul`: gauge is conjugation by points of
  `G`.
* `TauCeti.LocalCrossedWeilDeligneParameter.exists_smul_eq_iff_exists_conj_toFiniteForm_eq`: two
  parameters are gauge equivalent exactly when their finite forms are conjugate under the closed
  subgroup `G`.
* `TauCeti.LocalCrossedWeilDeligneParameter.exists_toFiniteForm_eq_iff`: the parameters with values
  in `G ⋊ Q` that come from a pair `(c, N)`.

## References

* A. Borel, *Automorphic L-functions*, in *Automorphic forms, representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2 (1979), §§2 and 8, for the finite form of the L-group.
* W. T. Gan, M. Harris, W. Sawin, *Local parameters of supercuspidal representations*, §3.1.
-/

public section

noncomputable section

open CategoryTheory WithConv
open _root_.ValuativeRel
open scoped TensorProduct

namespace TauCeti.LocalCrossedWeilDeligneParameter

open ClassFieldTheory GaloisRep _root_.TauCeti.CommHopfAlgCat ConstantGroup SemidirectProduct

universe u

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {E : Type u} [Field E] [CharZero E]
  {H : _root_.CommHopfAlgCat.{u} E} [Module.Finite E (Bialgebra.CotangentSpace E H)]
  {Q : Type u} [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
  {ρ : Q →* Aut H} {η : WeilGroup K →ₜ* Q}

/-- **The finite form of a Weil–Deligne parameter for an L-group**: the pair `(c, N)` gives the
parameter with values in the affine group `Spec H ⋊ Q` whose homomorphism is `w ↦ (c w, η w)` and
whose monodromy is the image of `N`. -/
def toFiniteForm (D : LocalCrossedWeilDeligneParameter K ρ η E) :
    GroupWeilDeligneParameter E (WeilGroup K) (action ρ).coordinateHopfAlgebra (weilDegree K)
      (Nat.card 𝓀[K]) where
  φ := (semidirectPoint ρ E).comp D.cocycle.toSemidirectHom
  isOpen_ker := by
    obtain ⟨U, hU⟩ := D.exists_openSubgroup
    obtain ⟨V, hV⟩ := η.exists_openSubgroup_map_eq_one
    refine Subgroup.isOpen_mono (H₁ := (U ⊓ V : OpenSubgroup (WeilGroup K)).toSubgroup)
      (fun w hw ↦ ?_) (U ⊓ V).isOpen
    have h : D.cocycle.toSemidirectHom w = 1 :=
      SemidirectProduct.ext (by simp [hU w hw.1]) (by simp [hV w hw.2])
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, h, map_one]
  N := semidirectLieEquiv ρ E D.monodromy
  exists_iterate_N := by
    rw [semidirectLieEquiv_apply]
    exact BialgHom.exists_iterate_leftInvariantDerivation_derivationComp_eq_zero _ _ <|
      exists_iterate_leftInvariantDerivation_tangentScalarExtensionEquiv_eq_zero D.monodromy_mem
  adDerivation_N w := by
    rw [MonoidHom.comp_apply, adDerivation_semidirectPoint_semidirectLieEquiv,
      D.apply_monodromy, map_smul, weilUnramifiedHom_apply, coe_residueCardUnit_zpow K E E E,
      Algebra.algebraMap_self_apply]

-- Not `@[simp]`: the lemmas `toFiniteForm_φ`, `coe_finiteFormEquiv_apply`,
-- `right_symm_semidirectPointsMulEquiv_toFiniteForm_φ` and `toFiniteForm_finiteFormEquiv_symm` are
-- not in `simp` normal form. In their left sides `simp` rewrites the carrier of
-- `(action ρ).coordinateHopfAlgebra` to the tensor product `H ⊗[E] coordinateRing E Q`.

/-- The homomorphism of the finite form is `w ↦ (c w, η w)`. -/
theorem toFiniteForm_φ (D : LocalCrossedWeilDeligneParameter K ρ η E) (w : WeilGroup K) :
    D.toFiniteForm.φ w = semidirectPoint ρ E (D.cocycle.toSemidirectHom w) :=
  (rfl)

/-- At an element `w` that maps to `1` in `Q`, the homomorphism of the finite form has the value
`c w`, a point of the normal factor. -/
theorem toFiniteForm_φ_of_apply_eq_one (D : LocalCrossedWeilDeligneParameter K ρ η E)
    {w : WeilGroup K} (hw : η w = 1) :
    D.toFiniteForm.φ w = BialgHom.mapDomain (action ρ).coordinateInl.hom (D.cocycle w) := by
  rw [toFiniteForm_φ, ← semidirectPoint_inl]
  exact congrArg _ (SemidirectProduct.ext (by simp) (by simp [hw]))

/-- The monodromy of the finite form is the image of the monodromy in the Lie algebra of
`Spec H ⋊ Q`. -/
@[simp]
theorem toFiniteForm_N (D : LocalCrossedWeilDeligneParameter K ρ η E) :
    D.toFiniteForm.N = semidirectLieEquiv ρ E D.monodromy :=
  (rfl)

/-- The finite forms have the same homomorphism exactly when the parameters have the same
cocycle. -/
theorem toFiniteForm_φ_eq_iff {D D' : LocalCrossedWeilDeligneParameter K ρ η E} :
    D.toFiniteForm.φ = D'.toFiniteForm.φ ↔ D.cocycle = D'.cocycle := by
  rw [← CrossedCocycle.toSemidirectHom_inj, DFunLike.ext_iff, DFunLike.ext_iff]
  simp only [toFiniteForm_φ, (semidirectPoint_injective ρ).eq_iff]

/-- A parameter is determined by its finite form. -/
theorem toFiniteForm_injective : Function.Injective
    (toFiniteForm : LocalCrossedWeilDeligneParameter K ρ η E → _) := fun D D' h ↦ by
  refine CrossedWeilDeligneParameter.ext (toFiniteForm_φ_eq_iff.mp (congrArg _ h)) ?_
  exact EquivLike.injective (semidirectLieEquiv ρ E) <| by
    rw [← toFiniteForm_N, ← toFiniteForm_N, h]

/-- **Gauge is conjugation**: the finite form of `g • D` is the conjugate of that of `D` by the
point `g` of the normal factor. -/
@[simp]
theorem toFiniteForm_smul (g : WithConv (H →ₐ[E] E))
    (D : LocalCrossedWeilDeligneParameter K ρ η E) :
    (g • D).toFiniteForm =
      D.toFiniteForm.conj (BialgHom.mapDomain (action ρ).coordinateInl.hom g) := by
  refine GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) ?_
  · rw [toFiniteForm_φ, GroupWeilDeligneParameter.conj_φ, toFiniteForm_φ, cocycle_smul,
      CrossedCocycle.toSemidirectHom_smul, map_mul, map_mul, map_inv, semidirectPoint_inl]
  · rw [toFiniteForm_N, GroupWeilDeligneParameter.conj_N, toFiniteForm_N, monodromy_smul,
      ← semidirectPoint_inl, adDerivation_semidirectPoint_inl_semidirectLieEquiv]

/-- Two parameters are gauge equivalent exactly when their finite forms are conjugate by a point of
the closed subgroup `Spec H` of `Spec H ⋊ Q`. -/
theorem exists_smul_eq_iff_exists_conj_toFiniteForm_eq
    {D D' : LocalCrossedWeilDeligneParameter K ρ η E} :
    (∃ g : WithConv (H →ₐ[E] E), g • D = D') ↔
      ∃ x ∈ CommHopfAlgCat.quotientPointsSubgroup (.of E (action ρ).coordinateHopfAlgebra)
        (HopfIdeal.kerOfSurjective _ (action ρ).coordinateInl_surjective) (CommAlgCat.of E E),
        D.toFiniteForm.conj x = D'.toFiniteForm := by
  rw [HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range]
  simp only [MonoidHom.mem_range, exists_exists_eq_and, ← toFiniteForm_smul,
    toFiniteForm_injective.eq_iff]

/-- The projection of the finite form to `Q` is `η`. -/
theorem right_symm_semidirectPointsMulEquiv_toFiniteForm_φ
    (D : LocalCrossedWeilDeligneParameter K ρ η E) (w : WeilGroup K) :
    ((semidirectPointsMulEquiv ρ E).symm (D.toFiniteForm.φ w)).right = η w := by
  rw [toFiniteForm_φ, ← semidirectPointsMulEquiv_apply, MulEquiv.symm_apply_apply,
    CrossedCocycle.right_toSemidirectHom, ContinuousMonoidHom.coe_toMonoidHom,
    MonoidHom.coe_ofClass]

/-- **The finite forms among all parameters**: a parameter with values in `Spec H ⋊ Q` is the finite
form of a pair `(c, N)` exactly when its projection to `Q` is `η`. -/
theorem exists_toFiniteForm_eq_iff {D : GroupWeilDeligneParameter E (WeilGroup K)
    (action ρ).coordinateHopfAlgebra (weilDegree K) (Nat.card 𝓀[K])} :
    (∃ D₀ : LocalCrossedWeilDeligneParameter K ρ η E, D₀.toFiniteForm = D) ↔
      ∀ w, ((semidirectPointsMulEquiv ρ E).symm (D.φ w)).right = η w := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨D₀, rfl⟩
    exact D₀.right_symm_semidirectPointsMulEquiv_toFiniteForm_φ
  let s := (semidirectPointsMulEquiv ρ E).symm.toMonoidHom.comp D.φ
  have hs_apply (w) : s w = (semidirectPointsMulEquiv ρ E).symm (D.φ w) := by
    rw [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  have hr : rightHom.comp s = η.toMonoidHom := MonoidHom.ext fun w ↦ by
    rw [MonoidHom.comp_apply, hs_apply, rightHom_eq_right, h, ContinuousMonoidHom.coe_toMonoidHom,
      MonoidHom.coe_ofClass]
  let c := CrossedCocycle.semidirectHomEquiv.symm
    (⟨s, hr⟩ : {s // rightHom.comp s = η.toMonoidHom})
  have hc : c.toSemidirectHom = s := by
    rw [← CrossedCocycle.coe_semidirectHomEquiv_apply, Equiv.apply_symm_apply]
  have hs (w) : semidirectPoint ρ E (c.toSemidirectHom w) = D.φ w := by
    rw [hc, hs_apply, ← semidirectPointsMulEquiv_apply, MulEquiv.apply_symm_apply]
  obtain ⟨N, hd⟩ := EquivLike.surjective (semidirectLieEquiv ρ E) D.N
  have hN (w) : semidirectAdjoint ρ E (c.toSemidirectHom w) N =
      (weilUnramifiedHom K (residueCardUnit K E E) w : E) • N := by
    refine EquivLike.injective (semidirectLieEquiv ρ E) ?_
    rw [← adDerivation_semidirectPoint_semidirectLieEquiv, hs, hd, D.adDerivation_N,
      map_smul, hd, weilUnramifiedHom_apply, coe_residueCardUnit_zpow K E E E,
      Algebra.algebraMap_self_apply]
  refine ⟨{ cocycle := c
            exists_openSubgroup := ⟨⟨D.φ.ker, D.isOpen_ker⟩, fun w hw ↦ ?_⟩
            monodromy := N
            monodromy_mem := mem_nilpotentConePoints_of_forall_apply_eq_smul c hN
            apply_monodromy := hN }, GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) ?_⟩
  · have h1 : c.toSemidirectHom w = 1 := semidirectPoint_injective ρ <| by
      rw [hs, map_one, MonoidHom.mem_ker.mp (OpenSubgroup.mem_toSubgroup.mpr hw)]
    rw [← CrossedCocycle.left_toSemidirectHom, h1, SemidirectProduct.one_left]
  · rw [toFiniteForm_φ, hs]
  · rw [toFiniteForm_N, hd]

variable (ρ η) in
/-- **Parameters for the L-group are parameters for its finite form**: the pairs `(c, N)` correspond
to the parameters with values in the affine group `Spec H ⋊ Q` whose projection to `Q` is `η`. -/
def finiteFormEquiv : LocalCrossedWeilDeligneParameter K ρ η E ≃
    {D : GroupWeilDeligneParameter E (WeilGroup K) (action ρ).coordinateHopfAlgebra (weilDegree K)
      (Nat.card 𝓀[K]) // ∀ w, ((semidirectPointsMulEquiv ρ E).symm (D.φ w)).right = η w} :=
  Equiv.ofBijective
    (fun D ↦ ⟨D.toFiniteForm, D.right_symm_semidirectPointsMulEquiv_toFiniteForm_φ⟩)
    ⟨fun _ _ h ↦ toFiniteForm_injective (congrArg Subtype.val h), fun D ↦
      (exists_toFiniteForm_eq_iff.mpr D.property).imp fun _ ↦ Subtype.ext⟩

/-- The equivalence `finiteFormEquiv` sends a parameter to its finite form. -/
theorem coe_finiteFormEquiv_apply (D : LocalCrossedWeilDeligneParameter K ρ η E) :
    (finiteFormEquiv ρ η D : GroupWeilDeligneParameter _ _ _ _ _) = D.toFiniteForm :=
  (rfl)

/-- The inverse of `finiteFormEquiv` sends a parameter to the pair with that finite form. -/
theorem toFiniteForm_finiteFormEquiv_symm
    (D : {D : GroupWeilDeligneParameter E (WeilGroup K) (action ρ).coordinateHopfAlgebra
      (weilDegree K) (Nat.card 𝓀[K]) //
        ∀ w, ((semidirectPointsMulEquiv ρ E).symm (D.φ w)).right = η w}) :
    ((finiteFormEquiv ρ η).symm D).toFiniteForm = D := by
  rw [← coe_finiteFormEquiv_apply, Equiv.apply_symm_apply]

end TauCeti.LocalCrossedWeilDeligneParameter
