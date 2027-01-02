/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.EssentiallyTempered
public import TauCeti.RepresentationTheory.WeilDeligne.Local.Crossed.FiniteForm
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.SemidirectProduct
import TauCeti.RepresentationTheory.WeilDeligne.Local.MonodromyUnique

/-!
# Pure and essentially tempered Weil–Deligne parameters with values in an L-group

Let `K` be a nonarchimedean local field with Weil group `W_K` and residue field of order `q`, and
let `G = Spec H` be an affine group over a field `E` of characteristic zero with finite-dimensional
Lie algebra, for example the dual group of a reductive group over `K`. Let `W_K` act on `G` through
a continuous homomorphism to a finite discrete group `Q`. This file studies the completions `(c, N)`
of a crossed cocycle `c : W_K → G(E)` to a Weil–Deligne parameter for the L-group of `G`
(`TauCeti.LocalCrossedWeilDeligneParameter`).

* The parameter is *pure* if its composite with every algebraic representation of the affine group
  `G ⋊ Q` is pure of weight `0`.
* It is *essentially tempered* at an embedding `ι : E → ℂ` if it is associated with a homomorphism
  `ψ` from `W_K × SL₂` to `G ⋊ Q` such that the image of `ψ|_{W_K}` in the adjoint representation is
  bounded at `ι`.

Both are defined through the parameter with values in `G ⋊ Q`
(`TauCeti.LocalCrossedWeilDeligneParameter.toFiniteForm`), and both are invariant under gauge. The
*adjoint composite* is a Weil–Deligne representation on the Lie algebra `𝔤` of `G`, on which `w`
acts by `z ↦ Ad(c w) (w • z)`, with monodromy `ad N`. If `E` is algebraically closed, `G` is of
finite type and the adjoint composite is Frobenius semisimple, then essential temperedness is a
condition on the adjoint composite, which does not involve `Q`.

**Uniqueness of the completion.** Let `E` be algebraically closed and `G` of finite type. A crossed
cocycle `c` has at most one essentially tempered completion, up to gauge by `G(E)`, and it does not
depend on `ι`. In terms of the L-group: the element of `(G ⋊ Q)(E)` that conjugates one completion
to another can be taken in the dual group. This uses that `G` has the full Lie algebra of `G ⋊ Q`.
The same holds for completions with pure adjoint composite, in particular for pure completions. The
cocycle `c` need not be semisimple, and `G` need not be connected or reductive.

## Main definitions

* `TauCeti.LocalCrossedWeilDeligneParameter.adjointComp`: the adjoint composite.
* `TauCeti.LocalCrossedWeilDeligneParameter.IsPure`: pure parameters.
* `TauCeti.LocalCrossedWeilDeligneParameter.IsEssentiallyTempered`: essentially tempered parameters.

## Main results

* `TauCeti.LocalCrossedWeilDeligneParameter.isEssentiallyTempered_iff_isMonodromyGrading`: essential
  temperedness in terms of the `ι`-weights of the adjoint composite. One direction,
  `TauCeti.LocalCrossedWeilDeligneParameter.IsEssentiallyTempered.isMonodromyGrading`, needs neither
  finite type nor Frobenius semisimplicity.
* `TauCeti.LocalCrossedWeilDeligneParameter.adjointComp_congrAction` and
  `TauCeti.LocalCrossedWeilDeligneParameter.isEssentiallyTempered_congrAction_iff`: the adjoint
  composite does not depend on `Q`, and essential temperedness does not if the adjoint composite is
  Frobenius semisimple, `E` is algebraically closed and `G` is of finite type.
* `TauCeti.LocalCrossedWeilDeligneParameter.isEssentiallyTempered_iff_of_monodromy_eq_zero`: without
  monodromy, it says that the adjoint composite is bounded at `ι`.
* `TauCeti.LocalCrossedWeilDeligneParameter.isEssentiallyTempered_of_isPure_adjointComp`: if the
  adjoint composite is Frobenius semisimple and pure of weight `0`, then the parameter is
  essentially tempered at every embedding.
* `TauCeti.LocalCrossedWeilDeligneParameter.IsEssentiallyTempered.exists_smul_eq` and
  `TauCeti.LocalCrossedWeilDeligneParameter.exists_smul_eq_of_isPure_adjointComp`: **uniqueness of
  the completion** up to gauge.
* `TauCeti.LocalCrossedWeilDeligneParameter.IsEssentiallyTempered.exists_smul_eq_iff`,
  `TauCeti.LocalCrossedWeilDeligneParameter.exists_smul_eq_iff_of_isPure_adjointComp` and
  `TauCeti.LocalCrossedWeilDeligneParameter.IsPure.exists_smul_eq_iff`: two such parameters are
  gauge equivalent exactly when their cocycles are.

## References

* W. T. Gan, M. Harris, W. Sawin, *Local parameters of supercuspidal representations*, §3.1,
  Definitions 3.1–3.3 and Lemma 3.5.
* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.3, Definition 2.6.
-/

public section

noncomputable section

open CategoryTheory WithConv
open _root_.ValuativeRel
open scoped TensorProduct

namespace TauCeti.LocalCrossedWeilDeligneParameter

open ClassFieldTheory ConstantGroup _root_.TauCeti.CommHopfAlgCat

universe u

section Basic

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {E : Type u} [Field E] [CharZero E]
  {H : _root_.CommHopfAlgCat.{u} E} [Module.Finite E (Bialgebra.CotangentSpace E H)]
  {Q : Type u} [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
  {ρ : Q →* Aut H} {η : WeilGroup K →ₜ* Q} {D : LocalCrossedWeilDeligneParameter K ρ η E}
  {ι : E →+* ℂ}

local notation "𝔤" => Module.Dual E (Bialgebra.CotangentSpace E H)

/-! ### The adjoint composite -/

variable (D) in
/-- **The adjoint composite** of a parameter `(c, N)` for an L-group: the Weil–Deligne
representation on the Lie algebra `𝔤` of `Spec H` on which `w` acts by `z ↦ Ad(c w) (w • z)`, with
monodromy `ad N`. The space is `E ⊗ 𝔤`, where the monodromy of `D` lies. -/
def adjointComp :
    WeilDeligneParameter E (WeilGroup K) (E ⊗[E] 𝔤) (weilDegree K) (Nat.card 𝓀[K]) :=
  D.toFiniteForm.adjointComp.transport (semidirectCotangentDualLieEquiv ρ).toLinearEquiv.symm

variable (D) in
/-- The adjoint composite is isomorphic to the adjoint composite of the finite form. -/
def adjointCompIso : WeilDeligneParameter.Iso D.adjointComp D.toFiniteForm.adjointComp :=
  (D.toFiniteForm.adjointComp.transportIso
    (semidirectCotangentDualLieEquiv ρ).toLinearEquiv.symm).symm

-- The next two lemmas are not `@[simp]`: they are not in `simp` normal form, because `simp`
-- rewrites the carrier of `(action ρ).coordinateHopfAlgebra` in their left sides.

variable (D) in
/-- The isomorphism `adjointCompIso` is the isomorphism of Lie algebras. -/
theorem adjointCompIso_apply (z : E ⊗[E] 𝔤) :
    D.adjointCompIso z = semidirectCotangentDualLieEquiv ρ z := by
  -- `adjointComp` is by definition a transport, and `rw` does not see through this definition in
  -- the type of the isomorphism.
  exact congrFun (D.toFiniteForm.adjointComp.coe_transportIso_symm
    (semidirectCotangentDualLieEquiv ρ).toLinearEquiv.symm) z

variable (D) in
/-- The inverse of `adjointCompIso` is the inverse of the isomorphism of Lie algebras. -/
theorem adjointCompIso_symm_apply
    (d : Module.Dual E (Bialgebra.CotangentSpace E (action ρ).coordinateHopfAlgebra)) :
    D.adjointCompIso.symm d = (semidirectCotangentDualLieEquiv ρ).symm d := by
  refine EquivLike.injective (semidirectCotangentDualLieEquiv ρ) ?_
  rw [← D.adjointCompIso_apply, WeilDeligneParameter.Iso.apply_symm_apply,
    LieEquiv.apply_symm_apply]

variable (D) in
/-- An element `w` acts on the adjoint composite by `z ↦ Ad(c w) (w • z)`. -/
@[simp]
theorem adjointComp_r_apply (w : WeilGroup K) :
    D.adjointComp.r w = semidirectAdjoint ρ E (D.cocycle.toSemidirectHom w) := by
  refine LinearMap.ext fun z ↦ ?_
  rw [adjointComp, WeilDeligneParameter.transport_r_apply, LinearEquiv.symm_symm,
    LinearEquiv.symm_apply_eq, LieEquiv.coe_toLinearEquiv,
    semidirectCotangentDualLieEquiv_apply, semidirectCotangentDualLieEquiv_apply,
    GroupWeilDeligneParameter.adjointComp_r_apply,
    Derivation.basePointsRepresentation_cotangentDualLieEquiv_symm, toFiniteForm_φ,
    adDerivation_semidirectPoint_semidirectLieEquiv]

variable (D) in
/-- The monodromy of the adjoint composite is `ad N`. -/
@[simp]
theorem adjointComp_N_apply (z : E ⊗[E] 𝔤) : D.adjointComp.N z = ⁅D.monodromy, z⁆ := by
  rw [adjointComp, WeilDeligneParameter.transport_N_apply, LinearEquiv.symm_symm,
    LinearEquiv.symm_apply_eq, LieEquiv.coe_toLinearEquiv, LieEquiv.map_lie,
    GroupWeilDeligneParameter.adjointComp_N_apply, toFiniteForm_N,
    ← semidirectCotangentDualLieEquiv_apply]

variable (D) in
/-- The adjoint composite does not depend on the finite quotient of `W_K`. -/
@[simp]
theorem adjointComp_congrAction {Q' : Type u} [Group Q'] [Finite Q'] [TopologicalSpace Q']
    [DiscreteTopology Q'] {ρ' : Q' →* Aut H} {η' : WeilGroup K →ₜ* Q'}
    (h : ∀ w, ρ' (η' w) = ρ (η w)) :
    (congrAction h D).adjointComp = D.adjointComp := by
  refine WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) (LinearMap.ext fun z ↦ ?_)
  · rw [adjointComp_r_apply, adjointComp_r_apply]
    exact semidirectAdjoint_congr
      (by rw [CrossedCocycle.left_toSemidirectHom, CrossedCocycle.left_toSemidirectHom,
        cocycle_congrAction_apply]) (by simpa using h w)
  · rw [adjointComp_N_apply, adjointComp_N_apply, monodromy_congrAction]

/-! ### Purity and essential temperedness -/

/-- A Weil–Deligne parameter for the L-group of `Spec H` is **pure** if its composite with every
finite-dimensional algebraic representation of the affine group `Spec H ⋊ Q` is pure of
weight `0`. -/
def IsPure (D : LocalCrossedWeilDeligneParameter K ρ η E) : Prop :=
  D.toFiniteForm.IsPure

/-- Unfolding lemma for `TauCeti.LocalCrossedWeilDeligneParameter.IsPure`. -/
theorem isPure_def : D.IsPure ↔ D.toFiniteForm.IsPure :=
  Iff.rfl

/-- **Purity is invariant under gauge.** -/
@[simp]
theorem isPure_smul_iff (g : WithConv (H →ₐ[E] E)) : (g • D).IsPure ↔ D.IsPure := by
  rw [isPure_def, isPure_def, toFiniteForm_smul, GroupWeilDeligneParameter.isPure_conj_iff]

/-- The adjoint composite of a pure parameter is pure of weight `0`. -/
theorem IsPure.isPure_adjointComp (h : D.IsPure) : D.adjointComp.IsPure 0 :=
  D.adjointCompIso.isPure_iff.mpr (isPure_def.mp h).isPure_adjointComp

/-- The adjoint composites of gauge equivalent parameters are pure of the same weights. -/
@[simp]
theorem isPure_adjointComp_smul_iff (g : WithConv (H →ₐ[E] E)) {w : ℤ} :
    (g • D).adjointComp.IsPure w ↔ D.adjointComp.IsPure w := by
  rw [(g • D).adjointCompIso.isPure_iff, D.adjointCompIso.isPure_iff, toFiniteForm_smul,
    GroupWeilDeligneParameter.isPure_adjointComp_conj_iff]

/-- A Weil–Deligne parameter for the L-group of `Spec H` is **essentially tempered at the
embedding** `ι : E → ℂ` if it is associated with a homomorphism `ψ` from `W_K × SL₂` to
`Spec H ⋊ Q`, for some square root `χ` of the character `w ↦ q ^ deg w`, such that the composite of
the restriction of `ψ` to `W_K` with the adjoint representation is bounded at `ι`. Here `deg` is
`TauCeti.ClassFieldTheory.weilDegree`. -/
def IsEssentiallyTempered (ι : E →+* ℂ) (D : LocalCrossedWeilDeligneParameter K ρ η E) : Prop :=
  D.toFiniteForm.IsEssentiallyTempered ι

/-- Unfolding lemma for `TauCeti.LocalCrossedWeilDeligneParameter.IsEssentiallyTempered`. -/
theorem isEssentiallyTempered_def :
    D.IsEssentiallyTempered ι ↔ D.toFiniteForm.IsEssentiallyTempered ι :=
  Iff.rfl

/-- **Essential temperedness is invariant under gauge.** -/
@[simp]
theorem isEssentiallyTempered_smul_iff (g : WithConv (H →ₐ[E] E)) :
    (g • D).IsEssentiallyTempered ι ↔ D.IsEssentiallyTempered ι := by
  rw [isEssentiallyTempered_def, isEssentiallyTempered_def, toFiniteForm_smul,
    GroupWeilDeligneParameter.isEssentiallyTempered_conj_iff]

/-- For a parameter without monodromy, essential temperedness at `ι` says that the adjoint composite
is bounded at `ι`. The square root of `q` is needed to associate a Weil–Deligne parameter with a
homomorphism on `W_K × SL₂`; it exists if `E` is algebraically closed. -/
theorem isEssentiallyTempered_iff_of_monodromy_eq_zero (hN : D.monodromy = 0)
    (hq : IsSquare (Nat.card 𝓀[K] : E)) :
    D.IsEssentiallyTempered ι ↔ Representation.IsIotaBounded ι D.adjointComp.r := by
  obtain ⟨χ, hχ⟩ := WeilDeligneParameter.exists_sq_eq_omega (E := E) (weilDegree K)
    (natCard_residueField_ne_zero K) hq
  rw [isEssentiallyTempered_def, D.adjointCompIso.toRepresentationEquiv.isIotaBounded_iff]
  exact GroupWeilDeligneParameter.isEssentiallyTempered_iff_of_N_eq_zero
    (by rw [toFiniteForm_N, hN, map_zero]) χ ((WeilDeligneParameter.sq_eq_omega_iff _).mp hχ)

/-- **The weights of an essentially tempered parameter.** Let `Φ` be a geometric Frobenius lift. If
the parameter is essentially tempered at `ι`, then the `ι`-weight parts of the action of `Φ` on the
adjoint composite are a monodromy grading of `ad N` centred at `0`. -/
theorem IsEssentiallyTempered.isMonodromyGrading [IsAlgClosed E] (h : D.IsEssentiallyTempered ι)
    {Φ : WeilGroup K} (hΦ : weilDegree K Φ = Multiplicative.ofAdd (-1)) :
    D.adjointComp.N.IsMonodromyGrading 0
      fun k ↦ iotaWeightPart ι (Nat.card 𝓀[K]) k (D.adjointComp.r Φ) :=
  (D.adjointCompIso.isMonodromyGrading_iotaWeightPart_iff ι Φ).mpr <|
    (isEssentiallyTempered_def.mp h).isMonodromyGrading Finite.one_lt_card.ne' hΦ

end Basic

/-! ### Algebraically closed coefficients -/

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {E : Type u} [Field E] [CharZero E] [IsAlgClosed E]
  {H : _root_.CommHopfAlgCat.{u} E} [Algebra.FiniteType E H]
  {Q : Type u} [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
  {ρ : Q →* Aut H} {η : WeilGroup K →ₜ* Q} {D D' : LocalCrossedWeilDeligneParameter K ρ η E}
  {ι ι' : E →+* ℂ}

/-- **Essential temperedness in terms of weights.** Let the adjoint composite be Frobenius
semisimple, and let `Φ` be a geometric Frobenius lift. The parameter is essentially tempered at `ι`
exactly when the `ι`-weight parts of the action of `Φ` on the adjoint composite are a monodromy
grading of `ad N` centred at `0`. The right side does not involve the finite group `Q`. -/
theorem isEssentiallyTempered_iff_isMonodromyGrading (hs : D.adjointComp.IsFrobeniusSemisimple)
    {Φ : WeilGroup K} (hΦ : weilDegree K Φ = Multiplicative.ofAdd (-1)) :
    D.IsEssentiallyTempered ι ↔ D.adjointComp.N.IsMonodromyGrading 0
      fun k ↦ iotaWeightPart ι (Nat.card 𝓀[K]) k (D.adjointComp.r Φ) := by
  rw [isEssentiallyTempered_def, D.adjointCompIso.isMonodromyGrading_iotaWeightPart_iff]
  exact GroupWeilDeligneParameter.isEssentiallyTempered_iff_isMonodromyGrading Finite.one_lt_card
    hΦ (finite_image_ker_weilDegree _ D.toFiniteForm.adjointComp.isOpen_ker)
    (D.adjointCompIso.isFrobeniusSemisimple_iff.mp hs)

/-- **Essential temperedness does not depend on the finite quotient** of `W_K`, if `E` is
algebraically closed, `Spec H` is of finite type and the adjoint composite is Frobenius
semisimple. -/
theorem isEssentiallyTempered_congrAction_iff {Q' : Type u} [Group Q'] [Finite Q']
    [TopologicalSpace Q'] [DiscreteTopology Q'] {ρ' : Q' →* Aut H} {η' : WeilGroup K →ₜ* Q'}
    (h : ∀ w, ρ' (η' w) = ρ (η w)) (hs : D.adjointComp.IsFrobeniusSemisimple) :
    (congrAction h D).IsEssentiallyTempered ι ↔ D.IsEssentiallyTempered ι := by
  obtain ⟨Φ, hΦ⟩ := surjective_weilDegree K (Multiplicative.ofAdd (-1))
  rw [isEssentiallyTempered_iff_isMonodromyGrading hs hΦ,
    isEssentiallyTempered_iff_isMonodromyGrading (by rwa [adjointComp_congrAction]) hΦ,
    adjointComp_congrAction]

/-- **Pure adjoint composites and essential temperedness.** Let the adjoint composite be
pure of weight `0` (for instance let the parameter be pure) and Frobenius semisimple. Then the
parameter is essentially tempered at every `ι`. -/
theorem isEssentiallyTempered_of_isPure_adjointComp (h : D.adjointComp.IsPure 0)
    (hs : D.adjointComp.IsFrobeniusSemisimple) (ι : E →+* ℂ) : D.IsEssentiallyTempered ι := by
  obtain ⟨Φ, hΦ⟩ := surjective_weilDegree K (Multiplicative.ofAdd (-1))
  exact isEssentiallyTempered_def.mpr <|
    GroupWeilDeligneParameter.isEssentiallyTempered_of_isPure_adjointComp
      (D.adjointCompIso.isPure_iff.mp h) Finite.card_pos.ne' hΦ
      (finite_image_ker_weilDegree _ D.toFiniteForm.adjointComp.isOpen_ker)
      (D.adjointCompIso.isFrobeniusSemisimple_iff.mp hs) ι

/-! ### Uniqueness of the completion -/

/-- **Uniqueness of the essentially tempered completion.** Two parameters `(c, N)` and `(c, N')` for
an L-group with the same crossed cocycle `c` that are essentially tempered are gauge equivalent: a
point of `Spec H`, the dual group, fixes `c` and maps `N` to `N'`. The cocycle need not be
semisimple, and the parameters can be essentially tempered at different embeddings. -/
theorem IsEssentiallyTempered.exists_smul_eq (h : D.IsEssentiallyTempered ι)
    (h' : D'.IsEssentiallyTempered ι') (hc : D'.cocycle = D.cocycle) :
    ∃ g : WithConv (H →ₐ[E] E), g • D = D' := by
  obtain ⟨Φ, hΦ⟩ := surjective_weilDegree K (Multiplicative.ofAdd (-1))
  exact exists_smul_eq_iff_exists_conj_toFiniteForm_eq.mpr <|
    (isEssentiallyTempered_def.mp h).exists_conj_eq (isEssentiallyTempered_def.mp h')
      (toFiniteForm_φ_eq_iff.mpr hc) Finite.one_lt_card.ne' hΦ
      ((action ρ).lieSubalgebra_kerOfSurjective_coordinateInl_eq_top E)

/-- **An essentially tempered parameter for an L-group is determined by its cocycle**: two
parameters that are essentially tempered, possibly at different embeddings, are gauge equivalent
exactly when their crossed cocycles are. -/
theorem IsEssentiallyTempered.exists_smul_eq_iff (h : D.IsEssentiallyTempered ι)
    (h' : D'.IsEssentiallyTempered ι') :
    (∃ g : WithConv (H →ₐ[E] E), g • D = D') ↔
      ∃ g : WithConv (H →ₐ[E] E), g • D.cocycle = D'.cocycle :=
  exists_smul_eq_iff_of_forall_smul fun g ↦
    ((isEssentiallyTempered_smul_iff g).mpr h).exists_smul_eq h'

/-- **Uniqueness of the completion with pure adjoint composite.** Two parameters for an L-group with
the same crossed cocycle and with adjoint composites pure of weight `0` are gauge equivalent.
Neither Frobenius semisimplicity nor an embedding into `ℂ` is needed. -/
theorem exists_smul_eq_of_isPure_adjointComp (h : D.adjointComp.IsPure 0)
    (h' : D'.adjointComp.IsPure 0) (hc : D'.cocycle = D.cocycle) :
    ∃ g : WithConv (H →ₐ[E] E), g • D = D' :=
  exists_smul_eq_iff_exists_conj_toFiniteForm_eq.mpr <|
    exists_conj_eq_of_isPure_adjointComp_weilGroup (D.adjointCompIso.isPure_iff.mp h)
      (D'.adjointCompIso.isPure_iff.mp h') (toFiniteForm_φ_eq_iff.mpr hc)
      ((action ρ).lieSubalgebra_kerOfSurjective_coordinateInl_eq_top E)

/-- **A parameter for an L-group with pure adjoint composite is determined by its cocycle**: two
parameters with adjoint composites pure of weight `0` are gauge equivalent exactly when their
crossed cocycles are. -/
theorem exists_smul_eq_iff_of_isPure_adjointComp (h : D.adjointComp.IsPure 0)
    (h' : D'.adjointComp.IsPure 0) :
    (∃ g : WithConv (H →ₐ[E] E), g • D = D') ↔
      ∃ g : WithConv (H →ₐ[E] E), g • D.cocycle = D'.cocycle :=
  exists_smul_eq_iff_of_forall_smul fun g ↦
    exists_smul_eq_of_isPure_adjointComp ((isPure_adjointComp_smul_iff g).mpr h) h'

/-- **A pure parameter for an L-group is determined by its cocycle**: two pure parameters are gauge
equivalent exactly when their crossed cocycles are. -/
theorem IsPure.exists_smul_eq_iff (h : D.IsPure) (h' : D'.IsPure) :
    (∃ g : WithConv (H →ₐ[E] E), g • D = D') ↔
      ∃ g : WithConv (H →ₐ[E] E), g • D.cocycle = D'.cocycle :=
  exists_smul_eq_iff_of_isPure_adjointComp h.isPure_adjointComp h'.isPure_adjointComp

end TauCeti.LocalCrossedWeilDeligneParameter
