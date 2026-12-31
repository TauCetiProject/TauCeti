/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.LinearAlgebra.End.MonodromyFiltration.Grading
public import TauCeti.NumberTheory.WeilNumber.Weight.IotaDecomposition
public import TauCeti.RepresentationTheory.IotaBounded.Basic
public import TauCeti.RepresentationTheory.Langlands.ArthurHom.Nilpotent
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Adjoint
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.RepresentationTheory.Langlands.ArthurHom.WeilDeligne
import TauCeti.RepresentationTheory.Langlands.ArthurHom.Weights
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple
import TauCeti.RepresentationTheory.WeilDeligne.Semisimple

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

Let `q ≠ 1`, and let `ι : E → ℂ` be a field embedding, `Φ` a geometric Frobenius lift, that is,
`deg Φ = -1`, and `ρ` a representation of `G` on `M`. On the space of weight `-j` of the cocharacter
of `ψ`, the operator `ρ(φ(Φ))` is `χ(Φ) ^ (-j) ρ(ψ(Φ))`. Since `χ(Φ) ^ 2 = q⁻¹`, all its eigenvalues
there have `ι`-weight `j` if `ρ ∘ ψ|_W` is bounded at `ι`. By the representation theory of `𝔰𝔩₂`
these spaces form a monodromy grading of `dρ(N)`. This gives the comparison of two ways to express
that the parameter is pure of weight `0` on `M` at `ι`: if the inertia image is finite and `ρ ∘ φ`
is Frobenius semisimple, then `ρ ∘ ψ|_W` is bounded at `ι` if and only if the `ι`-weight parts of
`ρ(φ(Φ))` are a monodromy grading of `dρ(N)` centred at `0`
(`TauCeti.GroupWeilDeligneParameter.isIotaBounded_iff_isMonodromyGrading_ofArthurHom`). For the
standard representation of `GLₙ` the first condition says that the Weil part is bounded.

In characteristic zero, and for `G` of finite type, a parameter is associated with some `ψ` as soon
as `N` is zero or is the lowering element of an `sl₂` triple whose neutral element is fixed by
`Ad ∘ φ` (`TauCeti.GroupWeilDeligneParameter.eq_ofArthurHom_ofWeil`,
`TauCeti.GroupWeilDeligneParameter.exists_eq_ofArthurHom_of_isSl2Triple`). If `E` is algebraically
closed and `G` has a reductive closed subgroup with the full Lie algebra, then every parameter whose
adjoint composite is Frobenius semisimple with finite inertia image is associated with some `ψ`,
unique up to conjugation by the points of that subgroup
(`TauCeti.GroupWeilDeligneParameter.exists_langlandsHom_eq_and_forall_exists_smul_eq`).

## Main definitions

* `TauCeti.GroupWeilDeligneParameter.ofArthurHom`: the parameter associated with `ψ` and `χ`.

## Main results

* `TauCeti.GroupWeilDeligneParameter.cocharacterWeightSpace_eq_iotaWeightPart_ofArthurHom` and
  `TauCeti.GroupWeilDeligneParameter.isMonodromyGrading_ofArthurHom`: boundedness of `ρ ∘ ψ|_W`
  implies that the `ι`-weight parts are the weight spaces of the cocharacter of `ψ`, and that they
  are a monodromy grading.
* `TauCeti.GroupWeilDeligneParameter.isIotaBounded_iff_isMonodromyGrading_ofArthurHom`: the
  equivalence of the two conditions.
* `TauCeti.GroupWeilDeligneParameter.exists_eq_ofArthurHom_of_isSl2Triple`: the parameters that are
  associated with some `ψ`.
* `TauCeti.GroupWeilDeligneParameter.exists_langlandsHom_eq_and_forall_exists_smul_eq`: existence,
  and uniqueness up to conjugacy, of `ψ` for a parameter whose adjoint composite is Frobenius
  semisimple with finite inertia image.

## References

* B. H. Gross, M. Reeder, *Arithmetic invariants of discrete Langlands parameters*, Duke Math. J.
  **154** (2010), 431–508, Proposition 2.2.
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

namespace GroupWeilDeligneParameter

variable {E : Type u} [Field E] {H : CommHopfAlgCat.{u} E} {W : Type*} [Group W]
  {deg : W →* Multiplicative ℤ} {q : ℕ}

section Weights

variable {χ : W →* Eˣ} {ι : E →+* ℂ} {Φ : W} {α : E}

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
    exact_mod_cast isIotaPure_of_sq_eq_zpow (ι := ι) (q := (q : ℚ)) (k := -1)
      (by exact_mod_cast hq0) (by exact_mod_cast hq) (by rw [h2, Rat.cast_natCast])
  have h := isIotaPure_iff_norm_apply_eq (ι := ι) (β := 0) (α := (χ Φ : E) ^ j * α)
    (Nat.cast_pos.2 hq0) (by exact_mod_cast hq)
  rw [zero_div, Real.rpow_zero] at h
  rw [← h, ← (hχΦ.zpow j).mul_left_iff (β := j), mul_neg_one, neg_add_cancel]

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
  exists_iterate_N := ψ.exists_iterate_leftInvariantDerivation_nilpotent_eq_zero
  adDerivation_N w := by
    rw [Derivation.adDerivation_pointsMulEquiv_symm, ψ.adjointRepresentation_langlandsHom_nilpotent,
      Units.val_pow_eq_pow_val, hχ]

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

/-- The homomorphism of a central twist of the parameter of `ψ` is the Langlands homomorphism of
the central twist of `ψ`. -/
theorem centralTwist_ofArthurHom_φ (z : W →* HopfAlgebra.center E H E)
    (hz : IsOpen (z.ker : Set W)) :
    ((ofArthurHom ψ χ hχ hψ).centralTwist z hz).φ = (ψ.centralTwist z).langlandsHom χ :=
  MonoidHom.ext fun w ↦ by
    rw [centralTwist_φ, ofArthurHom_φ, ArthurHom.langlandsHom_centralTwist_apply]

/-- A central twist of the parameter of `ψ` is the parameter of the central twist of `ψ`. -/
theorem centralTwist_ofArthurHom (z : W →* HopfAlgebra.center E H E)
    (hz : IsOpen (z.ker : Set W)) :
    (ofArthurHom ψ χ hχ hψ).centralTwist z hz = ofArthurHom (ψ.centralTwist z) χ hχ
      (centralTwist_ofArthurHom_φ ψ χ hχ hψ z hz ▸
        ((ofArthurHom ψ χ hχ hψ).centralTwist z hz).isOpen_ker) := by
  refine GroupWeilDeligneParameter.ext (centralTwist_ofArthurHom_φ ψ χ hχ hψ z hz) ?_
  rw [centralTwist_N, ofArthurHom_N, ofArthurHom_N, ArthurHom.nilpotent_centralTwist]

end Functoriality

section Purity

variable {ψ χ hχ hψ} {ι : E →+* ℂ} {Φ : W} [SeparatelyContinuousMul W] (M : Type*) [AddCommGroup M]
  [Module E M] [Comodule E H M] [FiniteDimensional E M] [IsAlgClosed E]

/-- **The `ι`-weights of the associated parameter.** Let `q ≠ 1`, let `(φ, N)` be the parameter
associated with `ψ`, let `ρ` be a representation of `G` on `M`, and suppose that the restriction of
`ρ ∘ ψ` to `W` is bounded at `ι`. Then the space of weight `-j` of the cocharacter of `ψ` is the
`ι`-weight-`j` part of `ρ(φ(Φ))`, for a geometric Frobenius lift `Φ`. -/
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
      (ψ.isMonodromyGrading_comoduleDifferential_nilpotent M).isInternal.submodule_iSup_eq_top).1
        hle) j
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
  refine Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h0 ↦ hv0 (Subtype.ext h0)⟩
  simpa using (ψ.basePointsRepresentation_langlandsHom_eq_smul_iff χ Φ hv).1 hvα

/-- **Bounded homomorphisms give monodromy gradings.** Let `q ≠ 1`, let `(φ, N)` be the parameter
associated with `ψ`, and suppose that the restriction of `ρ ∘ ψ` to `W` is bounded at `ι`. Then the
`ι`-weight parts of `ρ(φ(Φ))`, for a geometric Frobenius lift `Φ`, are a monodromy grading of
`dρ(N)` centred at `0`. In particular all `ι`-weights are integers. -/
theorem isMonodromyGrading_ofArthurHom (hq : q ≠ 1) (hΦ : deg Φ = Multiplicative.ofAdd (-1))
    (h : Representation.IsIotaBounded ι
      ((Comodule.basePointsRepresentation (H := H) M).comp ψ.weil)) :
    ((ofArthurHom ψ χ hχ hψ).algebraicComp M).N.IsMonodromyGrading 0
      fun k ↦ iotaWeightPart ι q k (((ofArthurHom ψ χ hχ hψ).algebraicComp M).r Φ) := by
  have := ι.charZero
  simp only [← cocharacterWeightSpace_eq_iotaWeightPart_ofArthurHom M hq hΦ h, algebraicComp_N,
    ofArthurHom_N]
  exact ψ.isMonodromyGrading_comoduleDifferential_nilpotent M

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

/-- **Monodromy gradings come from bounded homomorphisms.** Let `q ≠ 1`, let `(φ, N)` be the
parameter associated with `ψ`, and suppose that `ρ ∘ (φ, N)` is Frobenius semisimple with finite
inertia image. If the `ι`-weight parts of `ρ(φ(Φ))` are a monodromy grading of `dρ(N)` centred at
`0`, then the restriction of `ρ ∘ ψ` to `W` is bounded at `ι`. -/
theorem isIotaBounded_of_isMonodromyGrading_ofArthurHom
    (hI : (((ofArthurHom ψ χ hχ hψ).algebraicComp M).r '' (deg.ker : Set W)).Finite)
    (hq : q ≠ 1) (hΦ : deg Φ = Multiplicative.ofAdd (-1))
    (hs : ((ofArthurHom ψ χ hχ hψ).algebraicComp M).IsFrobeniusSemisimple)
    (h : ((ofArthurHom ψ χ hχ hψ).algebraicComp M).N.IsMonodromyGrading 0
      fun k ↦ iotaWeightPart ι q k (((ofArthurHom ψ χ hχ hψ).algebraicComp M).r Φ)) :
    Representation.IsIotaBounded ι
      ((Comodule.basePointsRepresentation (H := H) M).comp ψ.weil) := by
  have := ι.charZero
  have hgr := ψ.isMonodromyGrading_comoduleDifferential_nilpotent M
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
        ((norm_zpow_mul_eq_one_iff hχ hq hΦ j).2 hα) (Module.End.mem_eigenspace_iff.2 (by
          simpa using (ψ.basePointsRepresentation_langlandsHom_eq_smul_iff χ Φ hv).1 hvα)))
  · -- The eigenvalue `α` has some `ι`-weight, which is an integer because the pieces span.
    rcases eq_or_ne v 0 with rfl | hv0
    · exact zero_mem _
    obtain ⟨i, hi⟩ := exists_isIotaPure_of_hasEigenvalue h.isInternal.submodule_iSup_eq_top
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨hvα, hv0⟩)
    exact Submodule.mem_iSup_of_mem i
      ⟨hv, mem_iotaWeightPart_of_apply_eq_smul hi (Module.End.mem_eigenspace_iff.1 hvα)⟩

/-- **Boundedness and purity of weight `0` at `ι`.** Let `q ≠ 1`, let `(φ, N)` be the parameter
associated with `ψ`, and suppose that `ρ ∘ (φ, N)` is Frobenius semisimple with finite inertia
image. Then the restriction of `ρ ∘ ψ` to `W` is bounded at `ι` exactly when the `ι`-weight parts of
`ρ(φ(Φ))` are a monodromy grading of `dρ(N)` centred at `0`. For the standard representation of
`GLₙ` this compares boundedness of the Weil part with purity of weight `0` at `ι`. -/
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
some `ψ`. -/
theorem exists_eq_ofArthurHom_of_isSl2Triple (t : IsSl2Triple h e D.N)
    (hh : ∀ w, Derivation.adDerivation E
      ((Bialgebra.CounitAlgebra.pointsMulEquiv E H E).symm (D.φ w)) h = h)
    (χ : W →* Eˣ) (hχ : ∀ w, (χ w : E) ^ 2 = (q : E) ^ (deg w).toAdd) :
    ∃ (ψ : ArthurHom W H) (hψ : IsOpen ((ψ.langlandsHom χ).ker : Set W)),
      D = ofArthurHom ψ χ hχ hψ := by
  have hD := D.adDerivation_N
  simp only [Derivation.adDerivation_pointsMulEquiv_symm] at hh hD
  -- `N` is the raising element of the opposite triple `(-h, N, e)`.
  obtain ⟨ψ, ⟨hφ, -, hN⟩, -⟩ := ArthurHom.existsUnique_langlandsHom_eq_of_isSl2Triple (χ := χ)
    (ρ := D.φ) t.symm (fun w ↦ by rw [map_neg, hh])
    fun w ↦ by rw [hD, Units.val_pow_eq_pow_val, hχ]
  exact ⟨ψ, hφ ▸ D.isOpen_ker, GroupWeilDeligneParameter.ext hφ.symm hN.symm⟩

/-- **The Weil–Deligne form of a homomorphism on `W × SL₂`.** Let `G` be an affine group of finite
type over an algebraically closed field `E` of characteristic zero, and let `J` define a reductive
closed subgroup with the full Lie algebra, such as the dual group in an L-group. Let `χ` be a
character of `W` with `(χ w) ^ 2 = q ^ deg w`. Every Weil–Deligne parameter `(φ, N)` with values in
`G`, whose adjoint composite is Frobenius semisimple with finite inertia image, consists of the
Langlands homomorphism and the nilpotent element of an Arthur homomorphism, and the latter is unique
up to conjugation by the points of the subgroup. If the inertia image of `φ` itself is finite, then
so is that of the adjoint composite (`finite_image_adjointComp_r_ker`). -/
theorem exists_langlandsHom_eq_and_forall_exists_smul_eq [IsAlgClosed E] [SeparatelyContinuousMul W]
    {H : FiniteTypeCommHopfAlgCat.{u, u} E} {J : HopfIdeal E H}
    (hJ : reductiveCommHopfAlgProperty E (FiniteTypeCommHopfAlgCat.quotient H J))
    (hlie : J.lieSubalgebra (B := E) = ⊤) {χ : W →* Eˣ}
    (hχ : ∀ w, (χ w : E) ^ 2 = (q : E) ^ (deg w).toAdd)
    (D : GroupWeilDeligneParameter E W H deg q)
    (hI : (D.adjointComp.r '' (deg.ker : Set W)).Finite)
    (hD : D.adjointComp.IsFrobeniusSemisimple) :
    ∃ ψ : ArthurHom W H.obj, (ψ.langlandsHom χ = D.φ ∧ ψ.nilpotent = D.N) ∧
      ∀ ψ' : ArthurHom W H.obj, ψ'.langlandsHom χ = D.φ → ψ'.nilpotent = D.N →
        ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj J (CommAlgCat.of E E), g • ψ = ψ' := by
  have hss := hD.isSemisimpleRepresentation_r hI
  have : Representation.IsSemisimpleRepresentation
      ((Derivation.adjointRepresentation E H E).comp D.φ) := by
    refine (Representation.Equiv.isSemisimpleRepresentation_iff (.mk
      (Derivation.cotangentLinearEquiv (R := E) (A := H) (B := E)) fun w ↦
        LinearMap.ext fun x ↦ ?_)).1 hss
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, MonoidHom.comp_apply,
      adjointComp_r_apply, Derivation.cotangentLinearEquiv_basePointsRepresentation]
  refine ArthurHom.exists_langlandsHom_eq_and_forall_exists_smul_eq hJ hlie D.exists_iterate_N
    fun w ↦ ?_
  rw [← Derivation.adDerivation_pointsMulEquiv_symm, D.adDerivation_N, Units.val_pow_eq_pow_val, hχ]

end Existence

end GroupWeilDeligneParameter

end TauCeti
