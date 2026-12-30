/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.RationalFiltration
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
public import TauCeti.RepresentationTheory.PeriodRing.Labelled
import TauCeti.Algebra.Module.Lattice.GaloisStable.Basic
import TauCeti.Algebra.Module.Lattice.GaloisStable.Filtration
import TauCeti.RepresentationTheory.PeriodRing.ChangeOfRing
import TauCeti.RepresentationTheory.PeriodRing.Twist

/-!
# The Hodge filtration on period invariants

Let `A` be a discrete valuation ring with fraction field `B` and uniformizer `t`, and let
`θ : A → C` be the reduction to its residue field. Let a group `Γ` act on these rings, with
`g t = χ(g) t` for a character `χ : Γ → Fˣ`. The motivating example is `A = B_dR⁺`, `B = B_dR`,
`C = ℂ_p`, with `χ` the cyclotomic character and `F = ℚ_p`.

For a representation `V` of `Γ` over `F`, the period invariants `D = (B ⊗[F] V)^Γ` carry the
**Hodge filtration** `Filⁱ D = D ∩ tⁱ (A ⊗ V)`. Reducing `t⁻ⁱ d` modulo `t` gives the **symbol**
`Filⁱ D → C ⊗ V`. Its kernel is `Filⁱ⁺¹ D`, and its values are eigenvectors on which `Γ` acts
through `χ⁻ⁱ`. We prove that when `V` is `B`-admissible, in the sense that the comparison map
`B ⊗[L] D → B ⊗[F] V` is surjective, every such eigenvector is a symbol, and the eigenvectors for
the various `i` span `C ⊗ V`. For `B = B_dR` this is the theorem that de Rham representations are
Hodge–Tate, with `grⁱ D_dR(V) = (ℂ_p(i) ⊗ V)^Γ`.

The input on the period rings is the hypothesis `hinv`: modulo every `A`-submodule of `B`, each
`Γ`-invariant class comes from `L`. For `B_dR` it is a consequence of the theorem of Tate and Sen.
It lets one correct a lift of an eigenvector to an invariant, and by
`TauCeti.filtrationLattice_rationalFiltration` it shows that `A ⊗ V`, viewed in `B ⊗[L] D`, is
spanned by the vectors `t⁻ⁱ ⊗ d` with `d ∈ Filⁱ D`. The symbols of these `d` therefore span `C ⊗ V`.

In the normalization where the cyclotomic character has Hodge–Tate weight `1`, the eigenvectors of
weight `m` are those on which `Γ` acts through `χᵐ`. They are the invariants of the twist by `χ⁻ᵐ`,
and correspond to the filtration index `i = -m`.

## Main definitions

* `Representation.hodgeFiltration`: the filtration `Filⁱ D`.
* `Representation.hodgeSymbol`: the symbol `Filⁱ D → C ⊗ V`.
* `Representation.hodgeGradedEquiv`: the isomorphism `grⁱ D ≃ ((C ⊗ V)(χⁱ))^Γ` for admissible `V`.

## Main results

* `Representation.hodgeFiltration_antitone`, `Representation.iSup_hodgeFiltration`,
  `Representation.iInf_hodgeFiltration`: the filtration is decreasing, exhaustive and separated.
* `Representation.ker_hodgeSymbol`, `Representation.range_hodgeSymbol`: the kernel and the image of
  the symbol.
* `Representation.hodgeSymbol_periodInvariants_map`: the symbol is natural in `V`.
* `Representation.iSup_span_periodInvariants_charTwist_eq_top`,
  `Representation.iSup_labeledPeriodSpace_eq_top`: the eigenvectors span `C ⊗ V`, and their
  projections span `C ⊗[E] V` for every label `E → C` of the coefficients.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994), 113–184.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), §§2, 5 and 6.
-/

public section

noncomputable section

open Module TauCeti TensorProduct

namespace Representation

variable {F L Γ A B C V : Type*} [Field F] [CommRing A] [Field B] [Algebra F A] [Algebra F B]
  [Algebra A B] [IsScalarTower F A B] [AddCommGroup V] [Module F V]

section Inclusion

variable (F A B V) in
/-- The inclusion `A ⊗ V → B ⊗ V`. -/
private def incl : A ⊗[F] V →ₗ[A] B ⊗[F] V :=
  AlgebraTensorModule.rTensor F V (Algebra.linearMap A B)

private theorem incl_eq_rTensor (y : A ⊗[F] V) :
    incl F A B V y = (IsScalarTower.toAlgHom F A B).toLinearMap.rTensor V y := by
  induction y using TensorProduct.inductionOn with
  | tmul a v => simp [incl]
  | add y z hy hz => rw [map_add, map_add, hy, hz]

private theorem mem_standardLattice_iff {x : B ⊗[F] V} :
    x ∈ standardLattice F A B V ↔ ∃ y, incl F A B V y = x := by
  rw [standardLattice_eq_range, LinearMap.mem_range, incl]

variable (F V) in
private theorem incl_injective [FaithfulSMul A B] : Function.Injective (incl F A B V) := by
  intro y z h
  rw [incl_eq_rTensor, incl_eq_rTensor] at h
  exact Module.Flat.rTensor_preserves_injective_linearMap (M := V) _
    (FaithfulSMul.algebraMap_injective A B) h

private theorem incl_baseChange {W : Type*} [AddCommGroup W] [Module F W] (f : V →ₗ[F] W)
    (y : A ⊗[F] V) : incl F A B W (f.baseChange A y) = f.baseChange B (incl F A B V y) := by
  induction y using TensorProduct.inductionOn with
  | tmul a v => simp [incl]
  | add y z hy hz => simp only [map_add, hy, hz]

private theorem algebraMap_ne_zero [FaithfulSMul A B] {ϖ : A} (hϖ : ϖ ≠ 0) :
    algebraMap A B ϖ ≠ 0 :=
  (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr hϖ

end Inclusion

variable [Group Γ] [MulSemiringAction Γ B] [SMulCommClass Γ F B] (ρ : Representation F Γ V)

section Definition

variable [CommRing L] [Algebra L A] [Algebra L B] [IsScalarTower L A B] [SMulCommClass F L B]
  [SMulCommClass Γ L B]

/-- Subspaces of a period module are additive groups. Instance search does not find this by itself:
it does not identify the two additive monoid structures on a submodule of a submodule of a tensor
product. The instance is needed to form the graded pieces of a filtration. -/
instance instAddCommGroupSubmodulePeriodInvariants (S : Submodule L (ρ.periodInvariants B L)) :
    AddCommGroup S :=
  Submodule.addCommGroup (M := ρ.periodInvariants B L) S

variable (L B) in
/-- The **Hodge filtration** on the period invariants `D = (B ⊗ V)^Γ`, for a subring `A` of `B` and
an element `t` of `A`, the image of `ϖ` in `B`: its `i`-th step consists of the invariants lying in
`tⁱ (A ⊗ V)`. For `A = B_dR⁺`, `B = B_dR` and `t` a uniformizer, this is the filtration
`Filⁱ D_dR(V) = D_dR(V) ∩ (Filⁱ B_dR ⊗ V)`. In terms of the comparison map `B ⊗[L] D → B ⊗[F] V` it
is the filtration `TauCeti.rationalFiltration` induced on `D` by the preimage of `A ⊗ V`. -/
def hodgeFiltration (ϖ : A) (i : ℤ) : Submodule L (ρ.periodInvariants B L) :=
  rationalFiltration (D := ρ.periodInvariants B L) ϖ
    ((standardLattice F A B V).comap ((ρ.periodComparison B L).restrictScalars A)) i

variable {ρ} in
/-- An invariant `d` lies in `Filⁱ` exactly when `t⁻ⁱ d` lies in the image of `A ⊗ V`. -/
@[simp]
theorem mem_hodgeFiltration {ϖ : A} {i : ℤ} {d : ρ.periodInvariants B L} :
    d ∈ ρ.hodgeFiltration L B ϖ i ↔
      algebraMap A B ϖ ^ (-i) • (d : B ⊗[F] V) ∈ standardLattice F A B V := by
  rw [hodgeFiltration, mem_rationalFiltration, Submodule.mem_comap,
    LinearMap.restrictScalars_apply, periodComparison_tmul]

/-- The Hodge filtration is decreasing. -/
theorem hodgeFiltration_antitone {ϖ : A} (hϖ : algebraMap A B ϖ ≠ 0) :
    Antitone (ρ.hodgeFiltration L B ϖ) :=
  rationalFiltration_antitone hϖ

variable {ρ} in
/-- The map on period invariants induced by an intertwining map respects the Hodge filtrations. -/
theorem periodInvariants_map_mem_hodgeFiltration {W : Type*} [AddCommGroup W] [Module F W]
    {σ : Representation F Γ W} (f : ρ.IntertwiningMap σ) {ϖ : A} {i : ℤ}
    {d : ρ.periodInvariants B L} (hd : d ∈ ρ.hodgeFiltration L B ϖ i) :
    periodInvariants.map B L f d ∈ σ.hodgeFiltration L B ϖ i := by
  rw [mem_hodgeFiltration, mem_standardLattice_iff] at hd ⊢
  obtain ⟨y, hy⟩ := hd
  exact ⟨f.toLinearMap.baseChange A y, by
    rw [incl_baseChange, hy, map_smul, periodInvariants.coe_map]⟩

end Definition

section Action

variable [MulSemiringAction Γ A] [SMulDistribClass Γ A B]

private theorem periodAction_incl [SMulCommClass Γ F A] (g : Γ) (y : A ⊗[F] V) :
    ρ.periodAction B g (incl F A B V y) = incl F A B V (ρ.periodAction A g y) := by
  rw [incl_eq_rTensor, incl_eq_rTensor]
  exact ρ.periodAction_rTensor _ (fun g a ↦ (algebraMap.smul' g a B).symm) g y

private theorem periodAction_mem_standardLattice [SMulCommClass Γ F A] (g : Γ) {x : B ⊗[F] V}
    (hx : x ∈ standardLattice F A B V) : ρ.periodAction B g x ∈ standardLattice F A B V := by
  obtain ⟨y, rfl⟩ := mem_standardLattice_iff.mp hx
  exact mem_standardLattice_iff.mpr ⟨_, (periodAction_incl ρ g y).symm⟩

variable {ϖ : A} {χ : Γ →* Fˣ} (hϖχ : ∀ g : Γ, g • ϖ = (χ g : F) • ϖ)

omit [SMulCommClass Γ F B] in
include hϖχ in
private theorem smul_zpow_eq (g : Γ) (i : ℤ) :
    g • (algebraMap A B ϖ ^ i) = ((χ g ^ i : Fˣ) : F) • algebraMap A B ϖ ^ i := by
  rw [← MulSemiringAction.toRingHom_apply Γ B, map_zpow₀, MulSemiringAction.toRingHom_apply,
    ← algebraMap.smul', hϖχ, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
    mul_zpow, Algebra.smul_def, Units.val_zpow_eq_zpow_val, map_zpow₀]

end Action

section Exhaustive

variable [CommRing L] [Algebra L A] [Algebra L B] [IsScalarTower L A B] [SMulCommClass F L B]
  [SMulCommClass Γ L B] {ϖ : A}

/-- If `A` is a discrete valuation ring with fraction field `B` and `ϖ` is not a unit, the Hodge
filtration is exhaustive. -/
theorem iSup_hodgeFiltration [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A B]
    (hϖ : ¬IsUnit ϖ) : ⨆ i, ρ.hodgeFiltration L B ϖ i = ⊤ := by
  refine eq_top_iff.mpr fun d _ ↦ ?_
  obtain ⟨⟨a, ha⟩, hd⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors A) B
    (standardLattice F A B V : Set (B ⊗[F] V)) (d : B ⊗[F] V)
    (by
      rw [standardLattice_eq_span, Submodule.span_span_of_tower]
      exact (span_one_tmul_eq_top (A := B) (X := (id : V → V)) (by simp)).ge Submodule.mem_top)
  rw [Submodule.span_eq, Submonoid.mk_smul] at hd
  -- The denominator `a` divides a power of the nonunit `ϖ`.
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (nonZeroDivisors.ne_zero ha) hπ
  have hπϖ : π ∣ ϖ := by
    rw [← Ideal.mem_span_singleton, ← hπ.maximalIdeal_eq]
    exact (IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ
  obtain ⟨c, hc⟩ := hn.dvd.trans (pow_dvd_pow_of_dvd hπϖ n)
  refine Submodule.mem_iSup_of_mem (-n : ℤ) (mem_hodgeFiltration.mpr ?_)
  rw [neg_neg, zpow_natCast, ← map_pow, IsScalarTower.algebraMap_smul, hc, mul_comm, mul_smul]
  exact Submodule.smul_mem _ c hd

/-- The Hodge filtration does not depend on the uniformizer. -/
theorem hodgeFiltration_eq_of_irreducible [IsDomain A] [IsDiscreteValuationRing A]
    [IsFractionRing A B] {ϖ' : A} (hϖ : Irreducible ϖ) (hϖ' : Irreducible ϖ') :
    ρ.hodgeFiltration L B ϖ = ρ.hodgeFiltration L B ϖ' :=
  rationalFiltration_eq_of_irreducible hϖ hϖ'

/-- If divisibility in `A` is well-founded, for example if `A` is Noetherian, and `ϖ` is neither
zero nor a unit, the Hodge filtration is separated. -/
theorem iInf_hodgeFiltration [WfDvdMonoid A] [FaithfulSMul A B] (h0 : ϖ ≠ 0) (hϖ : ¬IsUnit ϖ) :
    ⨅ i, ρ.hodgeFiltration L B ϖ i = ⊥ := by
  have : IsDomain A := (FaithfulSMul.algebraMap_injective A B).isDomain (algebraMap A B)
  have h0' : algebraMap A B ϖ ≠ 0 := algebraMap_ne_zero h0
  refine eq_bot_iff.mpr fun d hd ↦ ?_
  have hd (i : ℤ) := mem_standardLattice_iff.mp
    (mem_hodgeFiltration.mp ((Submodule.mem_iInf _).mp hd i))
  obtain ⟨y, hy⟩ := hd 0
  rw [neg_zero, zpow_zero, one_smul] at hy
  -- The coordinates of `d = y` in a basis of `V` are divisible by all powers of `ϖ`.
  let b := (Basis.ofVectorSpace F V).baseChange A
  have hy0 : y = 0 := b.ext_elem fun k ↦ by
    by_contra hk
    rw [map_zero, zero_apply] at hk
    obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit hϖ hk
    obtain ⟨z, hz⟩ := hd (n + 1 : ℕ)
    have : ϖ ^ (n + 1) • z = y := incl_injective (B := B) F V <| by
      rw [map_smul, hz, hy, ← IsScalarTower.algebraMap_smul B, map_pow, smul_smul, zpow_neg,
        zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ h0'), one_smul]
    exact hn ⟨b.repr z k, by
      conv_lhs => rw [← this]
      rw [map_smul, smul_apply, smul_eq_mul]⟩
  rw [Submodule.mem_bot]
  exact Subtype.ext (by rw [← hy, hy0, map_zero, Submodule.coe_zero])

end Exhaustive

section Symbol

variable [FaithfulSMul A B] [CommRing L] [Algebra F L] [Algebra L A] [Algebra L B]
  [IsScalarTower L A B] [IsScalarTower F L A] [IsScalarTower F L B] [SMulCommClass Γ L B]
  [Field C] [Algebra F C] [Algebra L C] [IsScalarTower F L C]

private theorem hodgeSymbol_aux (θ : A →ₐ[F] C) {x : B ⊗[F] V}
    (hx : x ∈ standardLattice F A B V) {y : A ⊗[F] V} (hy : incl F A B V y = x) :
    θ.toLinearMap.rTensor V (mem_standardLattice_iff.mp hx).choose = θ.toLinearMap.rTensor V y :=
  congrArg _ <| incl_injective F V ((mem_standardLattice_iff.mp hx).choose_spec.trans hy.symm)

/-- The **symbol** `Filⁱ D → C ⊗ V` for an algebra homomorphism `θ : A → C`: the image of `d` is the
reduction `(θ ⊗ V)(t⁻ⁱ d)` of the vector `t⁻ⁱ d` of `A ⊗ V`. -/
def hodgeSymbol (θ : A →ₐ[L] C) (ϖ : A) (i : ℤ) :
    ρ.hodgeFiltration L B ϖ i →ₗ[L] C ⊗[F] V where
  toFun d := (θ.restrictScalars F).toLinearMap.rTensor V
    (mem_standardLattice_iff.mp (mem_hodgeFiltration.mp d.property)).choose
  map_add' d e := by
    rw [← map_add]
    refine hodgeSymbol_aux _ (mem_hodgeFiltration.mp (d + e).property) ?_
    rw [map_add, (mem_standardLattice_iff.mp (mem_hodgeFiltration.mp d.property)).choose_spec,
      (mem_standardLattice_iff.mp (mem_hodgeFiltration.mp e.property)).choose_spec, ← smul_add]
    rfl
  map_smul' a d := by
    have h := (mem_standardLattice_iff.mp (mem_hodgeFiltration.mp d.property)).choose_spec
    set y := (mem_standardLattice_iff.mp (mem_hodgeFiltration.mp d.property)).choose
    refine (hodgeSymbol_aux _ (mem_hodgeFiltration.mp (a • d).property)
      (y := algebraMap L A a • y) ?_).trans ?_
    · rw [map_smul, h, IsScalarTower.algebraMap_smul, smul_comm]
      rfl
    · rw [AlgHom.rTensor_toLinearMap_apply_smul, AlgHom.restrictScalars_apply, AlgHom.commutes,
        IsScalarTower.algebraMap_smul, RingHom.id_apply]

variable {ρ}

/-- The symbol of `d ∈ Filⁱ` is computed from any `y ∈ A ⊗ V` with image `t⁻ⁱ d` in `B ⊗ V`. -/
theorem hodgeSymbol_eq_of_rTensor_eq (θ : A →ₐ[L] C) {ϖ : A} {i : ℤ}
    {d : ρ.hodgeFiltration L B ϖ i} {y : A ⊗[F] V}
    (hy : (IsScalarTower.toAlgHom F A B).toLinearMap.rTensor V y =
      algebraMap A B ϖ ^ (-i) • ((d : ρ.periodInvariants B L) : B ⊗[F] V)) :
    ρ.hodgeSymbol θ ϖ i d = (θ.restrictScalars F).toLinearMap.rTensor V y :=
  hodgeSymbol_aux _ (mem_hodgeFiltration.mp d.property) ((incl_eq_rTensor y).trans hy)

private theorem exists_hodgeSymbol_eq (θ : A →ₐ[L] C) {ϖ : A} {i : ℤ}
    (d : ρ.hodgeFiltration L B ϖ i) :
    ∃ y, incl F A B V y = algebraMap A B ϖ ^ (-i) • ((d : ρ.periodInvariants B L) : B ⊗[F] V) ∧
      ρ.hodgeSymbol θ ϖ i d = (θ.restrictScalars F).toLinearMap.rTensor V y := by
  obtain ⟨y, hy⟩ := mem_standardLattice_iff.mp (mem_hodgeFiltration.mp d.property)
  exact ⟨y, hy, hodgeSymbol_eq_of_rTensor_eq θ ((incl_eq_rTensor y).symm.trans hy)⟩

/-- The symbol is natural in the representation. -/
theorem hodgeSymbol_periodInvariants_map {W : Type*} [AddCommGroup W] [Module F W]
    {σ : Representation F Γ W} (f : ρ.IntertwiningMap σ) (θ : A →ₐ[L] C) {ϖ : A} {i : ℤ}
    (d : ρ.hodgeFiltration L B ϖ i) :
    σ.hodgeSymbol θ ϖ i
        ⟨periodInvariants.map B L f d, periodInvariants_map_mem_hodgeFiltration f d.property⟩ =
      f.toLinearMap.baseChange C (ρ.hodgeSymbol θ ϖ i d) := by
  obtain ⟨y, hy, hd⟩ := exists_hodgeSymbol_eq θ d
  rw [hd, hodgeSymbol_eq_of_rTensor_eq θ (y := f.toLinearMap.baseChange A y)]
  · rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor,
      ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
      LinearMap.comp_apply]
  · rw [← incl_eq_rTensor, incl_baseChange, hy, map_smul, periodInvariants.coe_map]

variable [MulSemiringAction Γ A] [SMulDistribClass Γ A B] [SMulCommClass Γ F A]
  [MulSemiringAction Γ C] [SMulCommClass Γ F C] [SMulCommClass Γ L C]

/-- If `Γ` acts on the uniformizer through the character `χ`, then it acts on the symbol of
`d ∈ Filⁱ` through `χ⁻ⁱ`: the symbol is an invariant of the twist `(C ⊗ V)(χⁱ)`. -/
theorem hodgeSymbol_mem_periodInvariants {θ : A →ₐ[L] C} (hθ : ∀ (g : Γ) a, g • θ a = θ (g • a))
    {ϖ : A} {χ : Γ →* Fˣ} (hϖχ : ∀ g : Γ, g • ϖ = (χ g : F) • ϖ) {i : ℤ}
    (d : ρ.hodgeFiltration L B ϖ i) :
    ρ.hodgeSymbol θ ϖ i d ∈ (ρ.charTwist (χ ^ i)).periodInvariants C L := by
  obtain ⟨y, hy, hd⟩ := exists_hodgeSymbol_eq θ d
  have h (g : Γ) : ρ.periodAction A g y = ((χ g ^ (-i) : Fˣ) : F) • y := by
    refine incl_injective (B := B) F V ?_
    rw [← periodAction_incl, hy, periodAction_smul,
      (mem_periodInvariants_iff ρ).mp d.val.property g, smul_zpow_eq hϖχ, smul_assoc, ← hy,
      incl_eq_rTensor, incl_eq_rTensor, map_smul]
  refine (mem_periodInvariants_iff _).mpr fun g ↦ ?_
  rw [periodAction_charTwist, hd, periodAction_rTensor ρ (θ.restrictScalars F) hθ, h, map_smul,
    smul_smul, pow_apply, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
    Units.val_one, one_smul]

end Symbol

section Graded

variable [FaithfulSMul A B] [Field L] [Algebra F L] [Algebra L A] [Algebra L B]
  [IsScalarTower L A B] [IsScalarTower F L A] [IsScalarTower F L B] [SMulCommClass Γ L B]
  [Field C] [Algebra F C] [Algebra L C] [IsScalarTower F L C]
  {ϖ : A} (h0 : ϖ ≠ 0) {θ : A →ₐ[L] C} (hker : RingHom.ker (θ : A →+* C) = Ideal.span {ϖ})

include hker in
omit [Algebra F B] [Algebra A B] [IsScalarTower F A B] [FaithfulSMul A B] [Algebra L B]
  [IsScalarTower L A B] [IsScalarTower F L B] [Field B] in
private theorem rTensor_eq_zero_iff {y : A ⊗[F] V} :
    (θ.restrictScalars F).toLinearMap.rTensor V y = 0 ↔ ∃ z : A ⊗[F] V, ϖ • z = y := by
  have hex : Function.Exact (LinearMap.mulLeft F ϖ) (θ.restrictScalars F).toLinearMap := fun a ↦ by
    refine (RingHom.mem_ker (f := (θ : A →+* C))).symm.trans ?_
    rw [hker, Ideal.mem_span_singleton]
    exact exists_congr fun b ↦ eq_comm
  have hmul (z : A ⊗[F] V) : (LinearMap.mulLeft F ϖ).rTensor V z = ϖ • z := by
    induction z using TensorProduct.inductionOn with
    | tmul a v => simp [smul_tmul']
    | add y z hy hz => rw [map_add, hy, hz, smul_add]
  rw [Module.Flat.rTensor_exact V hex y, Set.mem_range]
  simp only [hmul]

variable {ρ} in
include h0 hker in
/-- Let `θ` have kernel generated by `ϖ ≠ 0`. The symbol of `d ∈ Filⁱ` vanishes exactly when
`d ∈ Filⁱ⁺¹`. -/
theorem hodgeSymbol_eq_zero_iff {i : ℤ} {d : ρ.hodgeFiltration L B ϖ i} :
    ρ.hodgeSymbol θ ϖ i d = 0 ↔
      (d : ρ.periodInvariants B L) ∈ ρ.hodgeFiltration L B ϖ (i + 1) := by
  have h0' : algebraMap A B ϖ ≠ 0 := algebraMap_ne_zero h0
  obtain ⟨y, hy, hd⟩ := exists_hodgeSymbol_eq θ d
  rw [hd, rTensor_eq_zero_iff hker, mem_hodgeFiltration, mem_standardLattice_iff]
  refine exists_congr fun z ↦ ?_
  rw [← (incl_injective (A := A) (B := B) F V).eq_iff, hy, map_smul,
    ← IsScalarTower.algebraMap_smul B ϖ, neg_add, zpow_add₀ h0', zpow_neg_one, mul_comm, mul_smul,
    eq_inv_smul_iff₀ h0']

include h0 hker in
/-- If the kernel of `θ` is generated by `ϖ ≠ 0`, the kernel of the symbol on `Filⁱ` is `Filⁱ⁺¹`. -/
theorem ker_hodgeSymbol (i : ℤ) : LinearMap.ker (ρ.hodgeSymbol (B := B) θ ϖ i) =
    (ρ.hodgeFiltration L B ϖ (i + 1)).comap (ρ.hodgeFiltration L B ϖ i).subtype :=
  Submodule.ext fun _ ↦ hodgeSymbol_eq_zero_iff h0 hker

variable [MulSemiringAction Γ A] [SMulDistribClass Γ A B] [SMulCommClass Γ F A]
  [MulSemiringAction Γ C] [SMulCommClass Γ F C] [SMulCommClass Γ L C]
  (hθ : Function.Surjective θ) (hθΓ : ∀ (g : Γ) a, g • θ a = θ (g • a))
  {χ : Γ →* Fˣ} (hϖχ : ∀ g : Γ, g • ϖ = (χ g : F) • ϖ)
  (hinv : ∀ (S : Submodule A B) (x : B), (∀ g : Γ, g • x - x ∈ S) →
    ∃ a : L, x - algebraMap L B a ∈ S)
  (hρ : Function.Surjective (ρ.periodComparison B L))

include h0 hθ hθΓ hϖχ hinv hρ in
/-- **The image of the symbol.** Suppose that `Γ`-invariant classes of `B` modulo `A`-submodules
come from `L`, that `θ` is surjective, and that the comparison map `B ⊗[L] D → B ⊗[F] V` is
surjective. Then every vector of `C ⊗ V` on which `Γ` acts through `χ⁻ⁱ` is the symbol of an element
of `Filⁱ D`. -/
theorem range_hodgeSymbol (i : ℤ) :
    LinearMap.range (ρ.hodgeSymbol (B := B) θ ϖ i) =
      (ρ.charTwist (χ ^ i)).periodInvariants C L := by
  have : SMulCommClass L Γ B := .symm Γ L B
  have h0' : algebraMap A B ϖ ≠ 0 := algebraMap_ne_zero h0
  refine le_antisymm ?_ fun w hw ↦ ?_
  · rintro _ ⟨d, rfl⟩
    exact hodgeSymbol_mem_periodInvariants hθΓ hϖχ d
  obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective V
    (show Function.Surjective (θ.restrictScalars F).toLinearMap from hθ) w
  obtain ⟨z, hz⟩ := hρ (algebraMap A B ϖ ^ i • incl F A B V y)
  -- Let `K` be the kernel of `θ ⊗ V`. Modulo `N = tⁱ K`, the vector `tⁱ y` depends only on `w`, so
  -- it is invariant.
  let K : Submodule A (A ⊗[F] V) :=
    { ((θ.restrictScalars F).toLinearMap.rTensor V).ker.toAddSubmonoid with
      smul_mem' a x hx := by
        refine LinearMap.mem_ker.mpr ?_
        rw [AlgHom.rTensor_toLinearMap_apply_smul, LinearMap.mem_ker.mp hx, smul_zero] }
  let N : Submodule A (B ⊗[F] V) := K.map
    (((LinearMap.lsmul B (B ⊗[F] V) (algebraMap A B ϖ ^ i)).restrictScalars A).comp (incl F A B V))
  have key (g : Γ) : g • z - z ∈ N.comap ((ρ.periodComparison B L).restrictScalars A) := by
    have hw' := (mem_periodInvariants_iff _).mp hw g
    rw [periodAction_charTwist, periodAction_rTensor ρ (θ.restrictScalars F) hθΓ, ← map_smul,
      ← sub_eq_zero, ← map_sub] at hw'
    refine ⟨_, hw', ?_⟩
    rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.lsmul_apply,
      LinearMap.restrictScalars_apply, map_sub, map_sub, ← periodAction_periodComparison, hz,
      periodAction_smul, smul_zpow_eq hϖχ, periodAction_incl, smul_sub, incl_eq_rTensor,
      incl_eq_rTensor, incl_eq_rTensor, map_smul, smul_comm, smul_assoc, pow_apply]
  -- Hence it is congruent modulo `N` to some invariant `d`.
  obtain ⟨d, u, hu, hd⟩ := TauCeti.exists_sub_one_tmul_mem_of_forall_smul_sub_mem
    (D := ρ.periodInvariants B L) hinv key
  rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.lsmul_apply,
    LinearMap.restrictScalars_apply, map_sub, hz, periodComparison_tmul, one_smul] at hd
  have hy : incl F A B V (y - u) = algebraMap A B ϖ ^ (-i) • (d : B ⊗[F] V) := by
    rw [zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero i h0'), map_sub, smul_sub, hd, sub_sub_cancel]
  refine ⟨⟨d, mem_hodgeFiltration.mpr (mem_standardLattice_iff.mpr ⟨_, hy⟩)⟩, ?_⟩
  rw [hodgeSymbol_eq_of_rTensor_eq θ ((incl_eq_rTensor _).symm.trans hy), map_sub,
    LinearMap.mem_ker.mp hu, sub_zero]

/-- **The graded pieces of the Hodge filtration.** Let `θ` be surjective with kernel generated by
`ϖ ≠ 0`. Suppose that `Γ`-invariant classes of `B` modulo `A`-submodules come from `L`, and that the
comparison map `B ⊗[L] D → B ⊗[F] V` is surjective. Then the symbol induces an isomorphism
`grⁱ D ≃ ((C ⊗ V)(χⁱ))^Γ`. -/
def hodgeGradedEquiv (i : ℤ) :
    (ρ.hodgeFiltration L B ϖ i ⧸
        (ρ.hodgeFiltration L B ϖ (i + 1)).comap (ρ.hodgeFiltration L B ϖ i).subtype) ≃ₗ[L]
      (ρ.charTwist (χ ^ i)).periodInvariants C L :=
  (Submodule.quotEquivOfEq _ _ (ker_hodgeSymbol ρ h0 hker i).symm).trans <|
    (ρ.hodgeSymbol θ ϖ i).quotKerEquivRange.trans <|
      LinearEquiv.ofEq _ _ (ρ.range_hodgeSymbol h0 hθ hθΓ hϖχ hinv hρ i)

/-- `hodgeGradedEquiv` sends the class of `d ∈ Filⁱ` to its symbol. -/
@[simp]
theorem coe_hodgeGradedEquiv_mk {i : ℤ} (d : ρ.hodgeFiltration L B ϖ i) :
    (hodgeGradedEquiv ρ h0 hker hθ hθΓ hϖχ hinv hρ i (Submodule.Quotient.mk d) : C ⊗[F] V) =
      ρ.hodgeSymbol θ ϖ i d := by
  rfl

omit h0 hker [FaithfulSMul A B] in
include hθΓ hϖχ hinv hρ in
/-- **Eigenvectors span the reduction.** Suppose that `Γ`-invariant classes of `B` modulo
`A`-submodules come from `L`, and that the comparison map `B ⊗[L] D → B ⊗[F] V` is surjective. Then
`C ⊗ V` is spanned over `C` by the vectors on which `Γ` acts through a power of `χ`. -/
theorem iSup_span_periodInvariants_charTwist_eq_top [IsDomain A] [IsDiscreteValuationRing A]
    [IsFractionRing A B] (hϖ : Irreducible ϖ) :
    ⨆ i : ℤ, Submodule.span C
      ((ρ.charTwist (χ ^ i)).periodInvariants C L : Set (C ⊗[F] V)) = ⊤ := by
  have : SMulCommClass L Γ B := .symm Γ L B
  set S := ⨆ i : ℤ, Submodule.span C
    ((ρ.charTwist (χ ^ i)).periodInvariants C L : Set (C ⊗[F] V))
  -- It suffices to consider the vectors `1 ⊗ v`, which are reductions of vectors of `A ⊗ V`.
  suffices hS : ∀ y : A ⊗[F] V, (θ.restrictScalars F).toLinearMap.rTensor V y ∈ S by
    rw [eq_top_iff, ← span_one_tmul_eq_top (R := F) (A := C) (X := (id : V → V)) (by simp),
      Submodule.span_le, Set.range_subset_iff]
    exact fun v ↦ by simpa using hS (1 ⊗ₜ v)
  intro y
  obtain ⟨z, hz⟩ := hρ (incl F A B V y)
  -- The lattice `A ⊗ V`, read in `B ⊗ D`, is spanned by the `t⁻ⁱ ⊗ d` with `d ∈ Filⁱ`.
  have hmem : z ∈
      filtrationLattice (D := ρ.periodInvariants B L) B ϖ (ρ.hodgeFiltration L B ϖ) := by
    unfold hodgeFiltration
    rw [filtrationLattice_rationalFiltration hinv hϖ fun g v hv ↦ ?_]
    · exact mem_standardLattice_iff.mpr ⟨y, hz.symm⟩
    · rw [Submodule.mem_comap, LinearMap.restrictScalars_apply] at hv ⊢
      rw [← periodAction_periodComparison]
      exact periodAction_mem_standardLattice ρ g hv
  -- So its reduction is spanned by the symbols of the `d`, which are eigenvectors.
  suffices h : ∃ y', incl F A B V y' = ρ.periodComparison B L z ∧
      (θ.restrictScalars F).toLinearMap.rTensor V y' ∈ S by
    obtain ⟨y', hy', hS'⟩ := h
    rwa [incl_injective (B := B) F V (hy'.trans hz)] at hS'
  clear hz
  rw [filtrationLattice_def] at hmem
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, d, hd, rfl⟩ := Set.mem_iUnion.mp hx
    obtain ⟨y', hy', hs⟩ := exists_hodgeSymbol_eq θ ⟨d, hd⟩
    refine ⟨y', hy'.trans (periodComparison_tmul ..).symm, hs ▸ ?_⟩
    exact Submodule.mem_iSup_of_mem i
      (Submodule.subset_span (hodgeSymbol_mem_periodInvariants hθΓ hϖχ _))
  | zero => exact ⟨0, by simp, by simp⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨y₁, h₁, h₁'⟩ := hx
    obtain ⟨y₂, h₂, h₂'⟩ := hx'
    exact ⟨y₁ + y₂, by rw [map_add, map_add, h₁, h₂], by rw [map_add]; exact add_mem h₁' h₂'⟩
  | smul a x _ hx =>
    obtain ⟨y₁, h₁, h₁'⟩ := hx
    refine ⟨a • y₁, by rw [map_smul, h₁, LinearMap.map_smul_of_tower], ?_⟩
    rw [AlgHom.rTensor_toLinearMap_apply_smul]
    exact Submodule.smul_mem _ _ h₁'

end Graded

section Labelled

variable {E : Type*} [CommSemiring E] [Algebra F E] [Module E V] [IsScalarTower F E V]
  (σ : Representation E Γ V)
  [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A B]
  [Field L] [Algebra F L] [Algebra L A] [Algebra L B] [IsScalarTower L A B]
  [IsScalarTower F L A] [IsScalarTower F L B] [SMulCommClass Γ L B]
  [Field C] [Algebra F C] [Algebra L C] [IsScalarTower F L C] [Algebra E C] [IsScalarTower F E C]
  [MulSemiringAction Γ A] [SMulDistribClass Γ A B] [SMulCommClass Γ F A]
  [MulSemiringAction Γ C] [SMulCommClass Γ F C] [SMulCommClass Γ L C]

/-- **Labelled eigenvectors span the reduction.** Let `σ` be a representation over an `F`-algebra
`E`, and let a label `E → C` be given. If the comparison map of `σ`, as a representation over `F`,
is surjective, then `C ⊗[E] V` is spanned by the projections of the vectors of `C ⊗[F] V` on which
`Γ` acts through a power of `χ`. The summand with eigencharacter `χᵐ` is spanned by the projected
symbols of `Fil⁻ᵐ D`. -/
theorem iSup_labeledPeriodSpace_eq_top {ϖ : A} (hϖ : Irreducible ϖ) {θ : A →ₐ[L] C}
    (hθΓ : ∀ (g : Γ) a, g • θ a = θ (g • a))
    {χ : Γ →* Fˣ} (hϖχ : ∀ g : Γ, g • ϖ = (χ g : F) • ϖ)
    (hinv : ∀ (S : Submodule A B) (x : B), (∀ g : Γ, g • x - x ∈ S) →
      ∃ a : L, x - algebraMap L B a ∈ S)
    (hσ : Function.Surjective ((σ.restrictScalars F).periodComparison B L)) :
    ⨆ m : ℤ, σ.labeledPeriodSpace C ((Units.coeHom F).comp (χ ^ m)) = ⊤ := by
  refine eq_top_iff.mpr fun w _ ↦ ?_
  obtain ⟨x, rfl⟩ := mapOfCompatibleSMul_surjective E F C C V w
  have hx := (σ.restrictScalars F).iSup_span_periodInvariants_charTwist_eq_top hθΓ hϖχ
    hinv hσ hϖ ▸ Submodule.mem_top (x := x)
  rw [← Submodule.mem_comap]
  refine (iSup_le fun i ↦ Submodule.span_le.mpr fun v hv ↦ ?_ : _ ≤ _) hx
  refine Submodule.mem_iSup_of_mem (-i) (mapOfCompatibleSMul_mem_labeledPeriodSpace C _ σ
    fun g ↦ ?_)
  have h := (mem_periodInvariants_iff _).mp hv g
  rw [periodAction_charTwist, ← Units.smul_def, ← eq_inv_smul_iff] at h
  rw [h, Units.smul_def, MonoidHom.comp_apply, Units.coeHom_apply, pow_apply, pow_apply, zpow_neg]

end Labelled

end Representation
