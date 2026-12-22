/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Lp
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.Group.CharacterAnnihilator
public import TauCeti.Topology.Algebra.GroupExtension.FactorSet
import TauCeti.MeasureTheory.Group.OpenSubgroup.AEInvariant
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Smooth vectors of the Schrödinger model are Schwartz–Bruhat functions

Let `B : X × Y → C` be a jointly continuous pairing of topological additive groups, `ψ` a locally
constant character of `C` (as is every continuous unitary character of a nonarchimedean local
field), and `H(W)` the Heisenberg group of `W = X × Y` in the half-form convention, with its
product topology (`TauCeti.FactorSet.Extension.instTopologicalSpace`). The Schrödinger operators
are `ρψ(t, (x, y)) φ (u) = ψ (t + B u y + ½ B x y) φ (u + x)` (`LinearMap.schroedinger_apply`).

If `φ : X → V` is locally constant with compact support `K`, every `h = (t, (x, y))` near `1`
fixes `φ` (`LinearMap.eventually_schroedinger_apply_eq_self`): `φ (u + x) = φ u` for all `u` once
`x` is small, by uniform local constancy of a compactly supported locally constant function, and
`ψ (t + B u y + ½ B x y) = 1` for all `u ∈ K` once `(t, x, y)` is small, by the tube lemma, since
`ψ` is trivial near `0`. So the stabilizer of `φ` is a neighbourhood of `1`, hence open.

Applied to the class of `φ` in `Lᵖ(X, μ; V)`, on which the Schrödinger operators act through the
pointwise ones (`LinearMap.schroedingerLp_toLp`), this shows that the Schwartz–Bruhat space
`S(X)` of locally constant compactly supported functions consists of smooth vectors of the `Lᵖ`
Schrödinger model (`LinearMap.toLp_mem_smoothVectors_schroedingerLp`); for `p = 2` this is the
inclusion `S(X) ⊆ L²(X)^∞` of the description of the smooth vectors of the Hilbert oscillator
model at nonarchimedean places. The same neighbourhood argument shows that the covariant
function on `H(W)` attached to `φ` is smooth in the induced model
(`LinearMap.mem_smoothVectors_heisenbergLagrangian_of_isLocallyConstant`).

Conversely, let `B` take values in the scalars and suppose that `(x, y) ↦ ψ (B x y)` has enough
character-reflexive subgroups (`LinearMap.HasCharacterReflexiveSubgroups`), as for a nondegenerate
form over a nonarchimedean local field, and that `X` is second countable. Then every smooth vector
`f` of the `Lᵖ` model is the class of a locally constant function with compact support
(`LinearMap.exists_isLocallyConstant_hasCompactSupport_ae_eq_of_mem_smoothVectors_schroedingerLp`).
Its open stabilizer contains the translations by a compact open subgroup `U'` and the modulations
by the annihilator `U^⊥` of a compact open subgroup `U` with `U^⊥^⊥ = U`. Invariance under `U'`
gives a locally constant representative
(`MeasureTheory.exists_isLocallyConstant_ae_eq_of_forall_ae_add_eq`), and invariance under the
modulations by `U^⊥` makes `f` vanish almost everywhere outside `U`
(`LinearMap.ae_mem_characterAnnihilator_flip_of_forall_ae_smul_eq`). Together with the inclusion
above, the smooth vectors of the `Lᵖ` model are exactly the classes of Schwartz–Bruhat functions
(`LinearMap.mem_smoothVectors_schroedingerLp_iff`); for `p = 2` this is the description
`L²(X)^∞ = S(X)` of the smooth vectors of the Hilbert oscillator model at nonarchimedean places.
The local-field case is in
`TauCeti/RepresentationTheory/Heisenberg/Schroedinger/Smooth/LocalField.lean`.

## Main results

* `LinearMap.eventually_schroedinger_apply_eq_self`: a locally constant compactly supported
  function is fixed by every Heisenberg element near `1`.
* `LinearMap.mem_smoothVectors_schroedinger`: its stabilizer is open, so it is a smooth vector
  of the Schrödinger representation on all functions.
* `LinearMap.toLp_mem_smoothVectors_schroedingerLp`: its class is a smooth vector of the
  Schrödinger representation on `Lᵖ`.
* `LinearMap.eventually_ae_add_eq_of_mem_smoothVectors_schroedingerLp`,
  `LinearMap.eventually_ae_smul_eq_of_mem_smoothVectors_schroedingerLp`: a smooth vector of the
  `Lᵖ` model is fixed by small translations and small modulations.
* `LinearMap.ae_mem_characterAnnihilator_flip_of_forall_ae_smul_eq`: a function fixed by the
  modulations by a subgroup vanishes almost everywhere outside its annihilator.
* `LinearMap.exists_isLocallyConstant_hasCompactSupport_ae_eq_of_mem_smoothVectors_schroedingerLp`:
  a smooth vector of the `Lᵖ` model is the class of a Schwartz–Bruhat function.
* `LinearMap.mem_smoothVectors_schroedingerLp_iff`: the smooth vectors of the `Lᵖ` model are
  exactly the classes of Schwartz–Bruhat functions.

## References

* S. Kudla, *Notes on the local theta correspondence* (1996), I.2.
-/

public section

noncomputable section

open Multiplicative TauCeti Set Function Filter Topology MeasureTheory
open scoped ENNReal

attribute [local instance] trivialMulDistribMulAction

namespace LinearMap

variable {R X Y C : Type*} [CommSemiring R] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup C] [Module R C] [Invertible (2 : R)]
  {B : X →ₗ[R] Y →ₗ[R] C}
  [TopologicalSpace X] [IsTopologicalAddGroup X] [TopologicalSpace Y] [TopologicalSpace C]
  [ContinuousAdd C] [ContinuousConstSMul R C]

section Pointwise

variable {k : Type*} [CommSemiring k] {ψ : AddChar C k} {V : Type*} [AddCommMonoid V]
  [Module k V]

/-- **Heisenberg elements near `1` fix a Schwartz–Bruhat function.** If `ψ` is locally constant
and `B` is jointly continuous, a locally constant function `φ` with compact support is fixed by
the Schrödinger operator of every `h` near `1`. -/
theorem eventually_schroedinger_apply_eq_self (hψ : IsLocallyConstant ψ)
    (hB : Continuous fun p : X × Y ↦ B p.1 p.2) {φ : X → V} (hφ : IsLocallyConstant φ)
    (hK : HasCompactSupport φ) :
    ∀ᶠ h in
      𝓝 (1 : (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension),
      B.schroedinger ψ V h φ = φ := by
  have hK' : IsCompact (support φ) :=
    LocallyConstant.hasCompactSupport_iff_isCompact_support (f := ⟨φ, hφ⟩) |>.mp hK
  -- `ψ` is trivial near `0`.
  have hN : ∀ᶠ c in 𝓝 (0 : C), ψ c = 1 :=
    (hψ.eventually_eq 0).mono fun c hc ↦ hc.trans (AddChar.map_zero_eq_one ψ)
  -- The phase `ψ (t + B u y + ½ B x y)` is trivial for `u ∈ support φ` and `(t, x, y)` near `0`.
  have hphase : ∀ᶠ p in 𝓝 (0 : C × X × Y), ∀ u ∈ support φ,
      ψ (p.1 + B u p.2.2 + ⅟(2 : R) • B p.2.1 p.2.2) = 1 :=
    hK'.eventually_forall_of_forall_eventually fun u _ ↦ by
      have hF : Continuous fun z : (C × X × Y) × X ↦
          z.1.1 + B z.2 z.1.2.2 + ⅟(2 : R) • B z.1.2.1 z.1.2.2 :=
        (continuous_fst.comp continuous_fst).add
          (hB.comp (f := fun z : (C × X × Y) × X ↦ (z.2, z.1.2.2)) (by fun_prop))
          |>.add ((hB.comp (f := fun z : (C × X × Y) × X ↦ (z.1.2.1, z.1.2.2))
            (by fun_prop)).const_smul _)
      exact (hF.tendsto' _ 0 (by simp)).eventually hN
  have htrans : ∀ᶠ p in 𝓝 (0 : C × X × Y), ∀ u, φ (u + p.2.1) = φ u :=
    ((continuous_fst.comp continuous_snd).tendsto' (0 : C × X × Y) 0 rfl).eventually
      (eventually_forall_apply_addAct_eq_of_hasCompactSupport hφ hK continuous_add add_zero
        add_neg_cancel_right)
  have hcoord : Continuous fun h :
      (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension ↦
        (h.left.toAdd, h.right.toAdd.1, h.right.toAdd.2) :=
    (continuous_toAdd.comp FactorSet.Extension.continuous_left).prodMk
      ((continuous_toAdd.comp FactorSet.Extension.continuous_right).fst.prodMk
        (continuous_toAdd.comp FactorSet.Extension.continuous_right).snd)
  filter_upwards [(hcoord.tendsto' 1 0 (by simp)).eventually (hphase.and htrans)]
    with h ⟨hp, ht⟩
  funext u
  rw [schroedinger_apply, ht u]
  by_cases hu : u ∈ support φ
  · rw [hp u hu, one_smul]
  · rw [notMem_support.mp hu, smul_zero]

variable [SeparatelyContinuousMul
  (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension]

/-- If `ψ` is locally constant and `B` is jointly continuous, a locally constant compactly
supported function has open stabilizer, so it is a smooth vector of the Schrödinger
representation on all functions `X → V`. -/
theorem mem_smoothVectors_schroedinger (hψ : IsLocallyConstant ψ)
    (hB : Continuous fun p : X × Y ↦ B p.1 p.2) {φ : X → V} (hφ : IsLocallyConstant φ)
    (hK : HasCompactSupport φ) :
    φ ∈ (B.schroedinger ψ V).smoothVectors :=
  Representation.mem_smoothVectors_iff.mpr <| Subgroup.isOpen_of_mem_nhds _ (g := 1) <|
    mem_of_superset (eventually_schroedinger_apply_eq_self hψ hB hφ hK) fun _ h ↦
      SetLike.mem_coe.mpr (Representation.mem_stabilizer.mpr h)

end Pointwise

section Lp

variable [MeasurableSpace X] [MeasurableAdd X] {k : Type*} [NormedField k] {ψ : AddChar C k}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace k V] {μ : Measure X} [μ.IsAddRightInvariant]
  {p : ℝ≥0∞}
  [SeparatelyContinuousMul
    (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension]

/-- **Schwartz–Bruhat functions are smooth vectors of the `Lᵖ` Schrödinger model.** If the unitary
character `ψ` is locally constant and `B` is jointly continuous, the `Lᵖ` class of a locally
constant compactly supported `φ ∈ Lᵖ(X, μ; V)` is fixed by an open subgroup of the Heisenberg
group. For `p = 2` this is the inclusion of `S(X)` in the smooth vectors of the Hilbert
Schrödinger model. -/
theorem toLp_mem_smoothVectors_schroedingerLp (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ) (hψc : IsLocallyConstant ψ)
    (hB : Continuous fun p : X × Y ↦ B p.1 p.2) {φ : X → V} (hφ : IsLocallyConstant φ)
    (hK : HasCompactSupport φ) (hφp : MemLp φ p μ) :
    hφp.toLp φ ∈ (B.schroedingerLp ψ V μ p hψ hm).smoothVectors := by
  refine Representation.mem_smoothVectors_iff.mpr (Subgroup.isOpen_mono ?_
    (Representation.mem_smoothVectors_iff.mp (mem_smoothVectors_schroedinger (V := V) hψc hB hφ
      hK)))
  intro h hh
  rw [Representation.mem_stabilizer] at hh ⊢
  rw [schroedingerLp_toLp hψ hm h hφp]
  exact MemLp.toLp_congr _ _ (Eventually.of_forall fun u ↦ congrFun hh u)

/-- **Schwartz–Bruhat functions are smooth vectors of the `Lᵖ` Schrödinger model**, for a measure
finite on compact sets: a locally constant compactly supported `φ` lies in every `Lᵖ`, and its
class is smooth. -/
theorem toLp_mem_smoothVectors_schroedingerLp_of_isFiniteMeasureOnCompacts
    [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ) (hψc : IsLocallyConstant ψ)
    (hB : Continuous fun p : X × Y ↦ B p.1 p.2) {φ : X → V} (hφ : IsLocallyConstant φ)
    (hK : HasCompactSupport φ) :
    (hφ.continuous.memLp_of_hasCompactSupport (μ := μ) (p := p) hK).toLp φ ∈
      (B.schroedingerLp ψ V μ p hψ hm).smoothVectors :=
  toLp_mem_smoothVectors_schroedingerLp hψ hm hψc hB hφ hK _

end Lp

end LinearMap

/-! ### Smooth vectors of the `Lᵖ` model are Schwartz–Bruhat functions -/

namespace LinearMap

section SmallElements

variable {R X Y C k V : Type*} [CommSemiring R] [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y] [AddCommGroup C] [Module R C] [Invertible (2 : R)] {B : X →ₗ[R] Y →ₗ[R] C}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace C] [MeasurableSpace X]
  [MeasurableAdd X] {μ : Measure X} [μ.IsAddRightInvariant] [NormedField k] {ψ : AddChar C k}
  [NormedAddCommGroup V] [NormedSpace k V] {p : ℝ≥0∞}
  [SeparatelyContinuousMul
    (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension]

/-- The elements `(0, w)` of the Heisenberg group with `w` near `0` fix a smooth vector of the
`Lᵖ` Schrödinger model. -/
private theorem eventually_schroedingerLp_ofAdd_eq_of_mem_smoothVectors (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ) {f : Lp V p μ}
    (hf : f ∈ (B.schroedingerLp ψ V μ p hψ hm).smoothVectors) :
    ∀ᶠ w in 𝓝 (0 : X × Y), B.schroedingerLp ψ V μ p hψ hm ⟨1, ofAdd w⟩ f = f := by
  have hcont : Continuous fun w : X × Y ↦
      (⟨1, ofAdd w⟩ :
        (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension) :=
    FactorSet.Extension.isInducing_leftRight.continuous_iff.mpr <|
      continuous_const.prodMk continuous_ofAdd
  exact (hcont.tendsto' 0 1 rfl).eventually <|
    (Representation.mem_smoothVectors_iff.mp hf).mem_nhds
      ((B.schroedingerLp ψ V μ p hψ hm).stabilizer f).one_mem

/-- A smooth vector `f` of the `Lᵖ` Schrödinger model is fixed by every small translation:
`f (u + x) = f u` for almost every `u`, for all `x` near `0`. -/
theorem eventually_ae_add_eq_of_mem_smoothVectors_schroedingerLp (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ) {f : Lp V p μ}
    (hf : f ∈ (B.schroedingerLp ψ V μ p hψ hm).smoothVectors) :
    ∀ᶠ x in 𝓝 (0 : X), (fun u ↦ f (u + x)) =ᵐ[μ] f := by
  filter_upwards [((by fun_prop : Continuous fun x : X ↦ ((x, 0) : X × Y)).tendsto' 0 0
    rfl).eventually (eventually_schroedingerLp_ofAdd_eq_of_mem_smoothVectors hψ hm hf)] with x hx
  filter_upwards [coeFn_schroedingerLp hψ hm ⟨1, ofAdd (x, 0)⟩ f] with u hu
  rw [hx] at hu
  simpa using hu.symm

/-- A smooth vector `f` of the `Lᵖ` Schrödinger model is fixed by every small modulation:
`ψ (B u y) • f u = f u` for almost every `u`, for all `y` near `0`. -/
theorem eventually_ae_smul_eq_of_mem_smoothVectors_schroedingerLp (hψ : ∀ c, ‖ψ c‖ = 1)
    (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ) {f : Lp V p μ}
    (hf : f ∈ (B.schroedingerLp ψ V μ p hψ hm).smoothVectors) :
    ∀ᶠ y in 𝓝 (0 : Y), ∀ᵐ u ∂μ, ψ (B u y) • f u = f u := by
  filter_upwards [((by fun_prop : Continuous fun y : Y ↦ ((0, y) : X × Y)).tendsto' 0 0
    rfl).eventually (eventually_schroedingerLp_ofAdd_eq_of_mem_smoothVectors hψ hm hf)] with y hy
  filter_upwards [coeFn_schroedingerLp hψ hm ⟨1, ofAdd (0, y)⟩ f] with u hu
  rw [hy] at hu
  simpa using hu.symm

end SmallElements

section Modulation

variable {R X Y k V : Type*} [CommSemiring R] [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y] {B : X →ₗ[R] Y →ₗ[R] R} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] {μ : Measure X} [Field k] [TopologicalSpace k] [T1Space k]
  {ψ : AddChar R k} [AddCommGroup V] [Module k V]

/-- **A function fixed by modulations is supported on an annihilator.** If, for every `y` in a
subgroup `U` of `Y`, the modulation `u ↦ ψ (B u y)` is continuous and fixes `f` almost everywhere,
then `f` vanishes almost everywhere outside the annihilator of `U` in `X`. -/
theorem ae_mem_characterAnnihilator_flip_of_forall_ae_smul_eq {U : AddSubgroup Y}
    (hc : ∀ y ∈ U, Continuous fun u ↦ ψ (B u y)) {f : X → V}
    (hf : ∀ y ∈ U, ∀ᵐ u ∂μ, ψ (B u y) • f u = f u) :
    ∀ᵐ u ∂μ, f u ≠ 0 → u ∈ U.characterAnnihilator ψ B.flip := by
  refine ae_iff.mpr (measure_null_of_locally_null _ fun u₀ hu₀ ↦ ?_)
  obtain ⟨y, hy, hne⟩ : ∃ y ∈ U, ψ (B u₀ y) ≠ 1 := by
    have hu₀' : ¬(f u₀ ≠ 0 → u₀ ∈ U.characterAnnihilator ψ B.flip) := hu₀
    simpa using (not_imp.mp hu₀').2
  -- Near `u₀` the modulation by `y` is not `1`, so it can fix `f u` only where `f u = 0`.
  have hnhds : {u | ψ (B u y) ≠ 1} ∈ 𝓝 u₀ :=
    (isOpen_compl_singleton.preimage (hc y hy)).mem_nhds hne
  refine ⟨_, inter_mem_nhdsWithin _ hnhds, measure_mono_null (fun u hu ↦ ?_) (ae_iff.mp (hf y hy))⟩
  obtain ⟨hu, hne'⟩ : ¬(f u ≠ 0 → u ∈ U.characterAnnihilator ψ B.flip) ∧ ψ (B u y) ≠ 1 := hu
  refine fun heq ↦ hu fun h0 ↦ (h0 ?_).elim
  have : (ψ (B u y) - 1) • f u = 0 := by rw [sub_smul, heq, one_smul, sub_self]
  exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne')

end Modulation

variable {R X Y k V : Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y] {B : X →ₗ[R] Y →ₗ[R] R} [Invertible (2 : R)] [TopologicalSpace R]
  [TopologicalSpace X] [IsTopologicalAddGroup X] [SecondCountableTopology X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [MeasurableAdd₂ X] [MeasurableNeg X] [TopologicalSpace Y]
  {μ : Measure X} [SFinite μ] [μ.IsAddRightInvariant]
  [NormedField k] {ψ : AddChar R k} [NormedAddCommGroup V] [NormedSpace k V] {p : ℝ≥0∞}
  [SeparatelyContinuousMul
    (⅟(2 : R) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension]

/-- **Smooth vectors of the `Lᵖ` Schrödinger model are Schwartz–Bruhat functions.** Suppose that
the pairing `(x, y) ↦ ψ (B x y)` has enough character-reflexive subgroups and that each modulation
`u ↦ ψ (B u y)` is continuous. If the stabilizer of `f ∈ Lᵖ(X, μ; V)` in the Heisenberg group is
open, then `f` is almost everywhere equal to a locally constant function with compact support. -/
theorem exists_isLocallyConstant_hasCompactSupport_ae_eq_of_mem_smoothVectors_schroedingerLp
    (hψ : ∀ c, ‖ψ c‖ = 1) (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ)
    (hc : ∀ y, Continuous fun u ↦ ψ (B u y)) (hrefl : B.HasCharacterReflexiveSubgroups ψ)
    {f : Lp V p μ} (hf : f ∈ (B.schroedingerLp ψ V μ p hψ hm).smoothVectors) :
    ∃ φ : X → V, IsLocallyConstant φ ∧ HasCompactSupport φ ∧ f =ᵐ[μ] φ := by
  -- A character-reflexive `U` whose annihilator modulates trivially: `f` lives on `U`.
  obtain ⟨U, hU, hUY⟩ := hrefl.exists_characterAnnihilator_subset_of_mem_nhds
    (eventually_ae_smul_eq_of_mem_smoothVectors_schroedingerLp hψ hm hf)
  have hsupp := ae_mem_characterAnnihilator_flip_of_forall_ae_smul_eq (fun y _ ↦ hc y)
    fun y hy ↦ hUY hy
  rw [hU.characterAnnihilator_characterAnnihilator_flip] at hsupp
  -- A character-reflexive `U'` of translations fixing `f`: `f` is locally constant.
  obtain ⟨U', hU', hU'X⟩ := hrefl.exists_subset_of_mem_nhds
    (eventually_ae_add_eq_of_mem_smoothVectors_schroedingerLp hψ hm hf)
  obtain ⟨g, hg, -, hfg⟩ := exists_isLocallyConstant_ae_eq_of_forall_ae_add_eq hU'.isOpen
    (Lp.aestronglyMeasurable f) fun x hx ↦ hU'X hx
  -- Cutting `g` off outside the compact open subgroup `U` gives the representative.
  have hUc : IsClosed (U : Set X) := U.isClosed_of_isOpen hU.isOpen
  refine ⟨(U : Set X).indicator g, ?_, HasCompactSupport.intro' hU.isCompact hUc
    fun x hx ↦ indicator_of_notMem hx g, ?_⟩
  · refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ ?_
    by_cases hx : x ∈ U
    · filter_upwards [hU.isOpen.mem_nhds hx, hg.eventually_eq x] with v hv hgv
      rw [indicator_of_mem hv, indicator_of_mem hx, hgv]
    · filter_upwards [hUc.isOpen_compl.mem_nhds hx] with v hv
      rw [indicator_of_notMem hv, indicator_of_notMem hx]
  · filter_upwards [hfg, hsupp] with u hu hu'
    by_cases hmem : u ∈ U
    · rw [indicator_of_mem hmem, hu]
    · rw [indicator_of_notMem hmem]
      exact not_not.mp (mt hu' hmem)

/-- **The smooth vectors of the `Lᵖ` Schrödinger model are the Schwartz–Bruhat functions.** For a
locally constant unitary character `ψ`, a jointly continuous pairing `B` such that
`(x, y) ↦ ψ (B x y)` has enough character-reflexive subgroups, and a translation-invariant measure,
an element of `Lᵖ(X, μ; V)` has open stabilizer in the Heisenberg group exactly when it is the class
of a locally constant function with compact support. For `p = 2` this identifies the smooth
vectors of the Hilbert Schrödinger model with `S(X)`. -/
theorem mem_smoothVectors_schroedingerLp_iff [ContinuousAdd R] [ContinuousConstSMul R R]
    (hψ : ∀ c, ‖ψ c‖ = 1) (hm : ∀ y, AEStronglyMeasurable (fun u ↦ ψ (B u y)) μ)
    (hψc : IsLocallyConstant ψ) (hB : Continuous fun p : X × Y ↦ B p.1 p.2)
    (hrefl : B.HasCharacterReflexiveSubgroups ψ) {f : Lp V p μ} :
    f ∈ (B.schroedingerLp ψ V μ p hψ hm).smoothVectors ↔
      ∃ φ : X → V, IsLocallyConstant φ ∧ HasCompactSupport φ ∧ f =ᵐ[μ] φ := by
  refine ⟨exists_isLocallyConstant_hasCompactSupport_ae_eq_of_mem_smoothVectors_schroedingerLp
    hψ hm (fun y ↦ hψc.continuous.comp (hB.comp (continuous_id.prodMk continuous_const))) hrefl,
    fun ⟨φ, hφ, hK, hfφ⟩ ↦ ?_⟩
  have hφp : MemLp φ p μ := (Lp.memLp f).ae_eq hfφ
  have hf : hφp.toLp φ = f := by
    rw [MemLp.toLp_congr hφp (Lp.memLp f) hfφ.symm, Lp.toLp_coeFn]
  exact hf ▸ toLp_mem_smoothVectors_schroedingerLp hψ hm hψc hB hφ hK hφp

end LinearMap
