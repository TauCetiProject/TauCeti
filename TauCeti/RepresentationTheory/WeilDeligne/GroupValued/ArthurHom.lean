/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.MonodromyFiltration.Grading
public import TauCeti.NumberTheory.WeilNumber.Weight.IotaDecomposition
public import TauCeti.RepresentationTheory.IotaBounded
public import TauCeti.RepresentationTheory.Langlands.ArthurHom.Nilpotent
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.LinearAlgebra.End.MonodromyFiltration.Sl2
import TauCeti.RepresentationTheory.Langlands.ArthurHom.Weights

/-!
# The Weil–Deligne parameter of a homomorphism from `W × SL₂`

Let `G` be an affine group over a field `E`, and let `ψ` be a homomorphism from `W` to the points of
`G` together with an algebraic homomorphism `SL₂ → G` centralized by its image, packaged as
`TauCeti.Langlands.ArthurHom`. Let `χ : W → Eˣ` be a square root of the character `w ↦ q ^ deg w`.
The Weil–Deligne parameter *associated with* `ψ` and `χ` is
(`TauCeti.GroupWeilDeligneParameter.ofArthurHom`)

`φ(w) = ψ(w, diag(χ(w), χ(w)⁻¹))`,  `N = dψ(E₀₁)`.

Here the group `SL₂` accounts for the monodromy. For an Arthur parameter, which has a second group
`SL₂`, the structure `ArthurHom` describes that other group instead; only the algebra of the
structure is used in this file.

Let `ι : E → ℂ` be a field embedding, `Φ` a geometric Frobenius lift, that is, `deg Φ = -1`, and `ρ`
a representation of `G` on `M`. On the space of weight `-j` of the cocharacter of `ψ`, the operator
`ρ(φ(Φ))` is `χ(Φ) ^ (-j) ρ(ψ(Φ))`. Since `χ(Φ) ^ 2 = q⁻¹`, all its eigenvalues there have
`ι`-weight `j` if `ρ ∘ ψ|_W` is bounded at `ι`. By the representation theory of `𝔰𝔩₂` these spaces
form a monodromy grading of `dρ(N)`. This gives the comparison of two ways to express that the
parameter is pure of weight `0` on `M` at `ι`: if the inertia image is finite and `ρ ∘ φ` is
Frobenius semisimple, then `ρ ∘ ψ|_W` is bounded at `ι` if and only if the `ι`-weight parts of
`ρ(φ(Φ))` are a monodromy grading of `dρ(N)` centred at `0`
(`TauCeti.GroupWeilDeligneParameter.isIotaBounded_iff_isMonodromyGrading_ofArthurHom`). For the
standard representation of `GLₙ` the first condition says that the Weil part is bounded.

In characteristic zero, and for `G` of finite type, a parameter is associated with some `ψ` as soon
as `N` is zero or is the lowering element of an `sl₂` triple whose neutral element is fixed by
`Ad ∘ φ` (`TauCeti.GroupWeilDeligneParameter.eq_ofArthurHom_ofWeil`,
`TauCeti.GroupWeilDeligneParameter.exists_eq_ofArthurHom_of_isSl2Triple`).

## Main definitions

* `TauCeti.GroupWeilDeligneParameter.ofArthurHom`: the parameter associated with `ψ` and `χ`.

## Main results

* `TauCeti.Langlands.ArthurHom.isMonodromyGrading_differential_nilpotent`: the weight spaces of the
  cocharacter of `ψ` are a monodromy grading of its nilpotent element.
* `TauCeti.GroupWeilDeligneParameter.cocharacterWeightSpace_eq_iotaWeightPart_ofArthurHom` and
  `TauCeti.GroupWeilDeligneParameter.isMonodromyGrading_ofArthurHom`: boundedness of `ρ ∘ ψ|_W`
  implies that the `ι`-weight parts are the weight spaces of the cocharacter of `ψ`, and that they
  are a monodromy grading.
* `TauCeti.GroupWeilDeligneParameter.isIotaBounded_iff_isMonodromyGrading_ofArthurHom`: the
  equivalence of the two conditions.
* `TauCeti.GroupWeilDeligneParameter.exists_eq_ofArthurHom_of_isSl2Triple`: the parameters that are
  associated with some `ψ`.

## References

* W. T. Gan, M. Harris, W. Sawin, *Local parameters of supercuspidal representations*, §3.1.
* R. Taylor, T. Yoshida, *Compatibility of local and global Langlands correspondences*, J. Amer.
  Math. Soc. 20 (2007), §1.
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.6.
-/

public section

open CategoryTheory Module TauCeti.Cocharacter TauCeti.Langlands WithConv

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

universe u

namespace Langlands.ArthurHom

variable {W : Type*} [Monoid W] {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k}

/-- The weight spaces of the cocharacter of `ψ`, in the opposite order, are a monodromy grading,
centred at `0`, of the nilpotent element of `ψ`. -/
theorem isMonodromyGrading_differential_nilpotent (ψ : ArthurHom W H) (M : Type*) [AddCommGroup M]
    [Module k M] [Comodule k H M] [FiniteDimensional k M] :
    (Comodule.differential (R := k) (H := H) (M := M) ψ.nilpotent).IsMonodromyGrading 0
      fun j ↦ ψ.cocharacter.cocharacterWeightSpace M (-j) := by
  have h := (ψ.isSl2TripleOrZero.symm.map
    (Comodule.differential (R := k) (H := H) (M := M))).isMonodromyGrading_toEnd_f (K := k) (M := M)
  rw [LieModule.toEnd_module_end, LieHom.id_apply] at h
  convert h using 2 with j
  ext x
  rw [ψ.cocharacterWeightSpace_cocharacter_eq_eigenspace, LieHom.id_apply,
    Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff, map_neg, LinearMap.neg_apply,
    Int.cast_neg, neg_smul, neg_eq_iff_eq_neg]

end Langlands.ArthurHom

namespace GroupWeilDeligneParameter

variable {E : Type u} [Field E] {H : CommHopfAlgCat.{u} E} {W : Type*} [Group W]
  {deg : W →* Multiplicative ℤ} {q : ℕ}

section Weights

variable {ψ : ArthurHom W H} {χ : W →* Eˣ} {ι : E →+* ℂ} {Φ : W} {α : E}

/-- If `χ ^ 2 = q ^ deg` and `Φ` is a geometric Frobenius lift, then `χ(Φ)` has `ι`-weight `-1`, so
`α` has `ι`-weight `j` exactly when `χ(Φ) ^ j α` has absolute value `1` at `ι`. -/
private theorem norm_zpow_mul_eq_one_iff (hχ : ∀ w, (χ w : E) ^ 2 = (q : E) ^ (deg w).toAdd)
    (hq : q ≠ 1) (hΦ : deg Φ = Multiplicative.ofAdd (-1)) (j : ℤ) :
    ‖ι ((χ Φ : E) ^ j * α)‖ = 1 ↔ IsIotaPure ι q j α := by
  have h2 := hχ Φ
  rw [hΦ, toAdd_ofAdd] at h2
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ pow_ne_zero 2 (χ Φ).ne_zero <| by
    rw [h2, h0, Nat.cast_zero, zero_zpow _ (by decide)]
  have hχΦ : IsIotaPure ι q (-1) (χ Φ : E) := by
    have h := (isIotaPure_ratCast_self_zpow (ι := ι) (q := (q : ℚ)) (by exact_mod_cast hq0)
      (by exact_mod_cast hq) (-1)).iotaWeight_eq
    rw [Rat.cast_natCast, Rat.cast_natCast, ← h2, iotaWeight_pow] at h
    exact ⟨(χ Φ).ne_zero, by push_cast at h; linarith⟩
  have h := isIotaPure_iff_norm_apply_eq (ι := ι) (β := 0) (α := (χ Φ : E) ^ j * α)
    (Nat.cast_pos.2 hq0) (by exact_mod_cast hq)
  rw [zero_div, Real.rpow_zero] at h
  rw [← h, ← (hχΦ.zpow j).mul_left_iff (β := j), mul_neg_one, neg_add_cancel]

/-- On the space of weight `-j` of the cocharacter of `ψ`, the Langlands homomorphism is
`χ ^ (-j) • ψ`. -/
private theorem langlandsHom_apply_eq_smul_iff {M : Type*} [AddCommGroup M] [Module E M]
    [Comodule E H M] {j : ℤ} {v : M} (hv : v ∈ ψ.cocharacter.cocharacterWeightSpace M (-j))
    (w : W) :
    Comodule.basePointsRepresentation (H := H) M (ψ.langlandsHom χ w) v = α • v ↔
      Comodule.basePointsRepresentation (H := H) M (ψ.weil w) v = ((χ w : E) ^ j * α) • v := by
  rw [ψ.basePointsRepresentation_langlandsHom_of_mem_cocharacterWeightSpace χ w hv, zpow_neg,
    ← Units.smul_def, inv_smul_eq_iff, Units.smul_def, smul_smul, Units.val_zpow_eq_zpow_val]

/-- If the `ι`-weight parts of an injective endomorphism at the integers span the space, then the
`ι`-weight of every eigenvalue is an integer. -/
private theorem exists_int_isIotaPure {M : Type*} [AddCommGroup M] [Module E M]
    [FiniteDimensional E M] {F : End E M} (hF : Function.Injective F)
    (h : ⨆ k : ℤ, iotaWeightPart ι q k F = ⊤) (hα : F.HasEigenvalue α) :
    ∃ k : ℤ, IsIotaPure ι q k α := by
  obtain ⟨v, hv⟩ := hα.exists_hasEigenvector
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact hv.2 (hF (by simpa using hv.apply_eq_smul))
  by_contra! hne
  have hdisj := (iSupIndep_iotaWeightPart (ι := ι) (q := q) (F := F)) (iotaWeight ι q α)
  rw [show ⨆ β, ⨆ (_ : β ≠ iotaWeight ι q α), iotaWeightPart ι q β F = ⊤ from
    top_le_iff.1 (h.ge.trans (iSup_le fun k ↦ le_iSup₂_of_le (k : ℝ)
      (fun hk ↦ hne k (hk ▸ isIotaPure_iotaWeight hα0)) le_rfl)), disjoint_top] at hdisj
  exact hv.2 ((Submodule.mem_bot E).1 (hdisj ▸
    mem_iotaWeightPart_of_apply_eq_smul (isIotaPure_iotaWeight hα0) hv.apply_eq_smul))

end Weights

variable [TopologicalSpace W]

/-- The **Weil–Deligne parameter associated with** a homomorphism `ψ` from `W × SL₂` to `G`, given
by an `ArthurHom`, and a square root `χ` of the character `w ↦ q ^ deg w`: the homomorphism is
`w ↦ ψ(w, diag(χ w, (χ w)⁻¹))` and the monodromy is the image of the raising matrix of `sl₂`. The
homomorphism must have open kernel. -/
noncomputable def ofArthurHom (ψ : ArthurHom W H) (χ : W →* Eˣ)
    (hχ : ∀ w, (χ w : E) ^ 2 = (q : E) ^ (deg w).toAdd)
    (hψ : IsOpen ((ψ.langlandsHom χ).ker : Set W)) : GroupWeilDeligneParameter E W H deg q where
  φ := ψ.langlandsHom χ
  isOpen_ker := hψ
  N := ψ.nilpotent
  exists_iterate_N := Bialgebra.exists_iterate_leftInvariantDerivation_eq_zero_of_forall_isNilpotent
    fun M hM ↦ by
      have : Module.Finite E M := hM
      exact ψ.isNilpotent_comoduleDifferential_nilpotent M
  adDerivation_N w := by
    rw [← Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm, ArthurHom.langlandsHom_apply,
      ← Derivation.adjointRepresentation_apply, map_mul, mul_apply_eq_comp,
      Derivation.adjointRepresentation_apply, Derivation.adjointRepresentation_apply,
      ← Derivation.adDerivationLieEquiv_apply, ← Derivation.adDerivationLieEquiv_apply,
      ψ.adDerivationLieEquiv_pointsHom_cocharacter_nilpotent, _root_.map_smul,
      ψ.adDerivationLieEquiv_weil_nilpotent, hχ]

variable (ψ : ArthurHom W H) (χ : W →* Eˣ)
  (hχ : ∀ w, (χ w : E) ^ 2 = (q : E) ^ (deg w).toAdd)
  (hψ : IsOpen ((ψ.langlandsHom χ).ker : Set W))

/-- The homomorphism of the associated parameter is the Langlands homomorphism of `ψ`. -/
@[simp]
theorem ofArthurHom_φ : (ofArthurHom ψ χ hχ hψ).φ = ψ.langlandsHom χ :=
  (rfl)

/-- The monodromy of the associated parameter is the nilpotent element of `ψ`. -/
@[simp]
theorem ofArthurHom_N : (ofArthurHom ψ χ hχ hψ).N = ψ.nilpotent :=
  (rfl)

/-- A parameter without monodromy is associated with the homomorphism that is trivial on `SL₂`. -/
theorem eq_ofArthurHom_ofWeil {D : GroupWeilDeligneParameter E W H deg q} (hN : D.N = 0) :
    D = ofArthurHom (.ofWeil D.φ) χ hχ (by simpa using D.isOpen_ker) :=
  GroupWeilDeligneParameter.ext (by simp) (by simp [hN])

section Functoriality

variable [SeparatelyContinuousMul W]

/-- The homomorphism of the conjugate of the parameter of `ψ` is the Langlands homomorphism of the
conjugate of `ψ`. -/
theorem conj_ofArthurHom_φ (g : WithConv (H →ₐ[E] E)) :
    ((ofArthurHom ψ χ hχ hψ).conj g).φ = (g • ψ).langlandsHom χ :=
  MonoidHom.ext fun w ↦ by rw [conj_φ, ofArthurHom_φ, ψ.langlandsHom_smul_apply]

/-- The conjugate of the parameter of `ψ` is the parameter of the conjugate of `ψ`. -/
theorem conj_ofArthurHom (g : WithConv (H →ₐ[E] E)) :
    (ofArthurHom ψ χ hχ hψ).conj g = ofArthurHom (g • ψ) χ hχ
      (conj_ofArthurHom_φ ψ χ hχ hψ g ▸ ((ofArthurHom ψ χ hχ hψ).conj g).isOpen_ker) := by
  refine GroupWeilDeligneParameter.ext (conj_ofArthurHom_φ ψ χ hχ hψ g) ?_
  rw [conj_N, ofArthurHom_N, ofArthurHom_N, ψ.nilpotent_smul,
    Derivation.adDerivationLieEquiv_apply, Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm]

/-- The homomorphism of the image of the parameter of `ψ` under a homomorphism of affine groups is
the Langlands homomorphism of the image of `ψ`. -/
theorem map_ofArthurHom_φ {H' : CommHopfAlgCat.{u} E} (f : H' ⟶ H) :
    ((ofArthurHom ψ χ hχ hψ).map f.hom).φ = (ψ.map f).langlandsHom χ :=
  MonoidHom.ext fun w ↦ by
    rw [map_φ, ofArthurHom_φ, ψ.langlandsHom_map, MonoidHom.comp_apply]

/-- The image of the parameter of `ψ` under a homomorphism of affine groups is the parameter of the
image of `ψ`. -/
theorem map_ofArthurHom {H' : CommHopfAlgCat.{u} E} (f : H' ⟶ H) :
    (ofArthurHom ψ χ hχ hψ).map f.hom = ofArthurHom (ψ.map f) χ hχ
      (map_ofArthurHom_φ ψ χ hχ hψ f ▸ ((ofArthurHom ψ χ hχ hψ).map f.hom).isOpen_ker) := by
  refine GroupWeilDeligneParameter.ext (map_ofArthurHom_φ ψ χ hχ hψ f) ?_
  rw [map_N, ofArthurHom_N, ofArthurHom_N, ψ.nilpotent_map]

end Functoriality

section Purity

variable {ψ χ hχ hψ} {ι : E →+* ℂ} {Φ : W} [SeparatelyContinuousMul W] (M : Type*) [AddCommGroup M]
  [Module E M] [Comodule E H M] [FiniteDimensional E M] [IsAlgClosed E]

/-- **The `ι`-weights of the associated parameter.** Let `(φ, N)` be the parameter associated with
`ψ`, let `ρ` be a representation of `G` on `M`, and suppose that the restriction of `ρ ∘ ψ` to `W`
is bounded at `ι`. Then the space of weight `-j` of the cocharacter of `ψ` is the `ι`-weight-`j`
part of `ρ(φ(Φ))`, for a geometric Frobenius lift `Φ`. -/
theorem cocharacterWeightSpace_eq_iotaWeightPart_ofArthurHom (hq : q ≠ 1)
    (hΦ : deg Φ = Multiplicative.ofAdd (-1))
    (h : Representation.IsIotaBounded ι
      ((Comodule.basePointsRepresentation (H := H) M).comp ψ.weil)) (j : ℤ) :
    ψ.cocharacter.cocharacterWeightSpace M (-j) =
      iotaWeightPart ι q j (((ofArthurHom ψ χ hχ hψ).algebraicComp M).r Φ) := by
  have := ι.charZero
  rw [algebraicComp_r, ofArthurHom_φ]
  suffices hle : ∀ j : ℤ, ψ.cocharacter.cocharacterWeightSpace M (-j) ≤ iotaWeightPart ι q j
      (Comodule.basePointsRepresentation (H := H) M (ψ.langlandsHom χ Φ)) from
    congr_fun (((iSupIndep_iotaWeightPart.comp Int.cast_injective).le_iff_eq_of_iSup_eq_top
      (ψ.isMonodromyGrading_differential_nilpotent M).isInternal.submodule_iSup_eq_top).1 hle) j
  intro j
  -- On the space of weight `-j`, the operator `φ(Φ)` is `χ(Φ) ^ (-j) • ψ(Φ)`.
  refine le_iotaWeightPart
    (fun _ hv ↦ ψ.mapsTo_basePointsRepresentation_langlandsHom_cocharacterWeightSpace χ Φ _ hv)
    (IsAlgClosed.splits _) fun α hα ↦ ?_
  rw [Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hα
  obtain ⟨⟨v, hv⟩, hvα, hv0⟩ := hα.exists_hasEigenvector
  have hvα : Comodule.basePointsRepresentation (H := H) M (ψ.langlandsHom χ Φ) v = α • v :=
    congr(($(Module.End.mem_eigenspace_iff.1 hvα)).val)
  refine (norm_zpow_mul_eq_one_iff hχ hq hΦ j).1 (h.norm_eq_one_of_hasEigenvalue (w := Φ) ?_)
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 ((langlandsHom_apply_eq_smul_iff hv Φ).1 hvα),
      fun h0 ↦ hv0 (Subtype.ext h0)⟩

/-- **Bounded homomorphisms give monodromy gradings.** Let `(φ, N)` be the parameter associated with
`ψ`, and suppose that the restriction of `ρ ∘ ψ` to `W` is bounded at `ι`. Then the `ι`-weight parts
of `ρ(φ(Φ))`, for a geometric Frobenius lift `Φ`, are a monodromy grading of `dρ(N)` centred at `0`.
In particular all `ι`-weights are integers. -/
theorem isMonodromyGrading_ofArthurHom (hq : q ≠ 1) (hΦ : deg Φ = Multiplicative.ofAdd (-1))
    (h : Representation.IsIotaBounded ι
      ((Comodule.basePointsRepresentation (H := H) M).comp ψ.weil)) :
    ((ofArthurHom ψ χ hχ hψ).algebraicComp M).N.IsMonodromyGrading 0
      fun k ↦ iotaWeightPart ι q k (((ofArthurHom ψ χ hχ hψ).algebraicComp M).r Φ) := by
  have := ι.charZero
  simp only [← cocharacterWeightSpace_eq_iotaWeightPart_ofArthurHom M hq hΦ h, algebraicComp_N,
    ofArthurHom_N]
  exact ψ.isMonodromyGrading_differential_nilpotent M

omit [IsAlgClosed E] in
/-- Finiteness of the inertia image passes from `ρ ∘ φ` to `ρ ∘ ψ`, because `χ ^ 2 = 1` on
inertia. -/
private theorem finite_image_weil_ker
    (hI : (((ofArthurHom ψ χ hχ hψ).algebraicComp M).r '' (deg.ker : Set W)).Finite) :
    ((fun w ↦ Comodule.basePointsRepresentation (H := H) M (ψ.weil w)) ''
      (deg.ker : Set W)).Finite := by
  refine (hI.image2 (fun A (u : Eˣ) ↦
    A * Comodule.basePointsRepresentation (H := H) M (pointsHom E ψ.cocharacter u)⁻¹)
    (Set.toFinite {1, -1})).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨_, ⟨w, hw, rfl⟩, χ w, ?_, ?_⟩
  · have h := hχ w
    rw [MonoidHom.mem_ker.1 hw, toAdd_one, zpow_zero, sq, mul_self_eq_one_iff] at h
    exact h.imp Units.ext fun h ↦ Units.ext h
  · dsimp only
    rw [algebraicComp_r, ofArthurHom_φ, ← map_mul, ArthurHom.langlandsHom_apply,
      mul_inv_cancel_right]

/-- **Monodromy gradings come from bounded homomorphisms.** Let `(φ, N)` be the parameter associated
with `ψ`, and suppose that `ρ ∘ (φ, N)` is Frobenius semisimple with finite inertia image. If the
`ι`-weight parts of `ρ(φ(Φ))` are a monodromy grading of `dρ(N)` centred at `0`, then the
restriction of `ρ ∘ ψ` to `W` is bounded at `ι`. -/
theorem isIotaBounded_of_isMonodromyGrading_ofArthurHom
    (hI : (((ofArthurHom ψ χ hχ hψ).algebraicComp M).r '' (deg.ker : Set W)).Finite)
    (hq : q ≠ 1) (hΦ : deg Φ = Multiplicative.ofAdd (-1))
    (hs : ((ofArthurHom ψ χ hχ hψ).algebraicComp M).IsFrobeniusSemisimple)
    (h : ((ofArthurHom ψ χ hχ hψ).algebraicComp M).N.IsMonodromyGrading 0
      fun k ↦ iotaWeightPart ι q k (((ofArthurHom ψ χ hχ hψ).algebraicComp M).r Φ)) :
    Representation.IsIotaBounded ι
      ((Comodule.basePointsRepresentation (H := H) M).comp ψ.weil) := by
  have := ι.charZero
  have hgr := ψ.isMonodromyGrading_differential_nilpotent M
  have hss := (hs.isSemisimple (w := Φ) (by simp [hΦ])).iSup_eigenspace_eq_top
  rw [algebraicComp_N, ofArthurHom_N, algebraicComp_r, ofArthurHom_φ] at h
  rw [algebraicComp_r, ofArthurHom_φ] at hss
  set F := Comodule.basePointsRepresentation (H := H) M (ψ.langlandsHom χ Φ)
  -- The weight spaces of the cocharacter are spanned by eigenvectors of `φ(Φ)`.
  have hsplit (j : ℤ) : ψ.cocharacter.cocharacterWeightSpace M (-j) ≤
      ⨆ α, ψ.cocharacter.cocharacterWeightSpace M (-j) ⊓ F.eigenspace α := by
    have hU := Submodule.inf_iSup_genEigenspace (f := F) (k := 1) fun _ hv ↦
      ψ.mapsTo_basePointsRepresentation_langlandsHom_cocharacterWeightSpace χ Φ (V := M) (-j) hv
    have hss' : ⨆ α, F.genEigenspace α 1 = ⊤ := hss
    rw [hss', inf_top_eq] at hU
    exact hU.le
  have hG := h.eq_of_le_iSup_inf hgr fun j ↦ (hsplit j).trans (iSup_le fun α v ⟨hv, hvα⟩ ↦ ?_)
  · refine Representation.isIotaBounded_of_iSup_eigenspace_eq_top (d := deg) (x := Φ) ?_ ?_ ?_
    · exact finite_image_weil_ker M hI
    · exact fun w ↦ Subgroup.mem_zpowers_iff.2 ⟨-(deg w).toAdd, by simp [hΦ, ← ofAdd_zsmul]⟩
    · rw [eq_top_iff, ← hgr.isInternal.submodule_iSup_eq_top]
      refine iSup_le fun j ↦ (hsplit j).trans (iSup_le fun α v ⟨hv, hvα⟩ ↦ ?_)
      rcases eq_or_ne v 0 with rfl | hv0
      · exact zero_mem _
      have hvG : v ∈ iotaWeightPart ι q j F := congr_fun hG j ▸ hv
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hvα
      have hα := isIotaPure_of_mem_iotaWeightPart hvG hv0 hvα
      exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem
        ((norm_zpow_mul_eq_one_iff hχ hq hΦ j).2 hα)
        (Module.End.mem_eigenspace_iff.2 ((langlandsHom_apply_eq_smul_iff hv Φ).1 hvα)))
  · -- The eigenvalue `α` has some `ι`-weight, which is an integer because the pieces span.
    rcases eq_or_ne v 0 with rfl | hv0
    · exact zero_mem _
    obtain ⟨i, hi⟩ := exists_int_isIotaPure (Representation.apply_bijective _ _).injective
      h.isInternal.submodule_iSup_eq_top (Module.End.hasEigenvalue_of_hasEigenvector ⟨hvα, hv0⟩)
    exact Submodule.mem_iSup_of_mem i
      ⟨hv, mem_iotaWeightPart_of_apply_eq_smul hi (Module.End.mem_eigenspace_iff.1 hvα)⟩

/-- **Boundedness and purity of weight `0` at `ι`.** Let `(φ, N)` be the parameter associated with
`ψ`, and suppose that `ρ ∘ (φ, N)` is Frobenius semisimple with finite inertia image. Then the
restriction of `ρ ∘ ψ` to `W` is bounded at `ι` exactly when the `ι`-weight parts of `ρ(φ(Φ))` are a
monodromy grading of `dρ(N)` centred at `0`. For the standard representation of `GLₙ` this compares
boundedness of the Weil part with purity of weight `0` at `ι`. -/
theorem isIotaBounded_iff_isMonodromyGrading_ofArthurHom
    (hI : (((ofArthurHom ψ χ hχ hψ).algebraicComp M).r '' (deg.ker : Set W)).Finite)
    (hq : q ≠ 1) (hΦ : deg Φ = Multiplicative.ofAdd (-1))
    (hs : ((ofArthurHom ψ χ hχ hψ).algebraicComp M).IsFrobeniusSemisimple) :
    Representation.IsIotaBounded ι
        ((Comodule.basePointsRepresentation (H := H) M).comp ψ.weil) ↔
      ((ofArthurHom ψ χ hχ hψ).algebraicComp M).N.IsMonodromyGrading 0
        fun k ↦ iotaWeightPart ι q k (((ofArthurHom ψ χ hχ hψ).algebraicComp M).r Φ) :=
  ⟨isMonodromyGrading_ofArthurHom M hq hΦ,
    isIotaBounded_of_isMonodromyGrading_ofArthurHom M hI hq hΦ hs⟩

end Purity

section Existence

variable [CharZero E] [Algebra.FiniteType E H] {D : GroupWeilDeligneParameter E W H deg q}
  {h e : Derivation E H (Bialgebra.CounitAlgebra E H E)}

/-- **Parameters associated with a homomorphism from `W × SL₂`.** Let `(φ, N)` be a parameter such
that `N` is the lowering element of an `sl₂` triple `(h, e, N)` with `Ad(φ(w)) h = h` for all `w`.
For every square root `χ` of the character `w ↦ q ^ deg w`, the parameter is associated with `χ` and
some `ψ`. The restriction of `ψ` to `W` is `w ↦ φ(w) μ(χ(w))⁻¹`, where `μ` is the cocharacter of the
opposite triple `(-h, N, e)`. -/
theorem exists_eq_ofArthurHom_of_isSl2Triple (t : IsSl2Triple h e D.N)
    (hh : ∀ w, Derivation.adDerivation E
      ((Bialgebra.CounitAlgebra.pointsMulEquiv E H E).symm (D.φ w)) h = h)
    (χ : W →* Eˣ) (hχ : ∀ w, (χ w : E) ^ 2 = (q : E) ^ (deg w).toAdd) :
    ∃ (ψ : ArthurHom W H) (hψ : IsOpen ((ψ.langlandsHom χ).ker : Set W)),
      D = ofArthurHom ψ χ hχ hψ := by
  have hAd (g : WithConv (H →ₐ[E] E)) (x : Derivation E H (Bialgebra.CounitAlgebra E H E)) :
      Derivation.adDerivationLieEquiv E (Derivation.pointInCounitAlgebra E g) x =
        Derivation.adjointRepresentation (R := E) (A := H) E g x := by
    rw [Derivation.adDerivationLieEquiv_apply, Derivation.adjointRepresentation_apply]
  simp_rw [← Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm,
    ← Derivation.adjointRepresentation_apply] at hh
  -- The Arthur homomorphism of the opposite triple `(-h, N, e)`, trivial on `W`, has the
  -- cocharacter `μ`, which commutes with `φ` because `Ad ∘ φ` fixes `-h`.
  let ψ₀ : ArthurHom W H := .ofSl2Triple 1 t.symm
    (fun w ↦ by rw [hAd, one_apply, map_one, one_apply_eq_self])
    (fun w ↦ by rw [hAd, one_apply, map_one, one_apply_eq_self])
  have hN : ψ₀.nilpotent = D.N := ArthurHom.nilpotent_ofSl2Triple ..
  have hh₀ : ψ₀.neutral = -h := ArthurHom.neutral_ofSl2Triple ..
  have hμ₀ : ψ₀.cocharacter = t.symm.cocharacter := ArthurHom.cocharacter_ofSl2Triple ..
  have hμ (w : W) (u : Eˣ) : Commute (D.φ w) (pointsHom E ψ₀.cocharacter u) := by
    rw [hμ₀]
    exact t.symm.commute_pointsHom_cocharacter
      (by rw [← Derivation.adjointRepresentation_apply, map_neg, hh]) u
  -- The homomorphism `φ' : w ↦ φ(w) μ(χ(w))⁻¹` fixes `-h` and `N`.
  let φ' : W →* WithConv (H →ₐ[E] E) :=
    (D.φ.noncommCoprod (pointsHom E ψ₀.cocharacter) hμ).comp ((MonoidHom.id W).prod χ⁻¹)
  have hφ' (w : W) : φ' w = D.φ w * pointsHom E ψ₀.cocharacter (χ w)⁻¹ := by
    simp [φ', MonoidHom.noncommCoprod_apply, -map_inv]
  have hh' (w : W) : Derivation.adDerivationLieEquiv E (Derivation.pointInCounitAlgebra E (φ' w))
      (-h) = -h := by
    have := ψ₀.adDerivationLieEquiv_pointsHom_cocharacter_neutral (χ w)⁻¹
    rw [hAd, hh₀] at this
    rw [hAd, hφ', map_mul, mul_apply_eq_comp, this, map_neg, hh]
  have hN' (w : W) : Derivation.adDerivationLieEquiv E (Derivation.pointInCounitAlgebra E (φ' w))
      D.N = D.N := by
    have := ψ₀.adDerivationLieEquiv_pointsHom_cocharacter_nilpotent (χ w)⁻¹
    have hD := D.adDerivation_N w
    rw [← Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm,
      ← Derivation.adjointRepresentation_apply] at hD
    rw [hAd, hN] at this
    rw [hAd, hφ', map_mul, mul_apply_eq_comp, this, map_smul, hD, ← hχ, smul_smul, ← mul_pow,
      Units.inv_mul, one_pow, one_smul]
  let ψ : ArthurHom W H := .ofSl2Triple φ' t.symm hh' hN'
  have hψφ : ψ.langlandsHom χ = D.φ := MonoidHom.ext fun w ↦ by
    rw [ArthurHom.langlandsHom_apply, ArthurHom.cocharacter_ofSl2Triple, ← hμ₀,
      ArthurHom.weil_ofSl2Triple, hφ', map_inv, inv_mul_cancel_right]
  exact ⟨ψ, hψφ ▸ D.isOpen_ker, GroupWeilDeligneParameter.ext hψφ.symm
    (ArthurHom.nilpotent_ofSl2Triple ..).symm⟩

end Existence

end GroupWeilDeligneParameter

end TauCeti
