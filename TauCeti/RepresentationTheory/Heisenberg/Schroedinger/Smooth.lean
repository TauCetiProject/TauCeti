/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Lp
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.GroupExtension.FactorSet
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Schwartz–Bruhat functions are smooth vectors of the Schrödinger model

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

## Main results

* `LinearMap.eventually_schroedinger_apply_eq_self`: a locally constant compactly supported
  function is fixed by every Heisenberg element near `1`.
* `LinearMap.isOpen_stabilizer_schroedinger`: its stabilizer is open.
* `LinearMap.toLp_mem_smoothVectors_schroedingerLp`: its class is a smooth vector of the
  Schrödinger representation on `Lᵖ`.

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
          (hB.comp (continuous_snd.prodMk (continuous_snd.comp (continuous_snd.comp
            continuous_fst))))
          |>.add ((hB.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_fst)))).const_smul _)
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

/-- If `ψ` is locally constant and `B` is jointly continuous, the stabilizer of a locally constant
compactly supported function under the Schrödinger representation is open. -/
theorem isOpen_stabilizer_schroedinger (hψ : IsLocallyConstant ψ)
    (hB : Continuous fun p : X × Y ↦ B p.1 p.2) {φ : X → V} (hφ : IsLocallyConstant φ)
    (hK : HasCompactSupport φ) :
    IsOpen (SetLike.coe ((B.schroedinger ψ V).stabilizer φ)) :=
  Subgroup.isOpen_of_mem_nhds _ (g := 1)
    ((eventually_schroedinger_apply_eq_self hψ hB hφ hK).mono fun _ h ↦ h)

/-- A locally constant compactly supported function is a smooth vector of the Schrödinger
representation on all functions `X → V`. -/
theorem mem_smoothVectors_schroedinger (hψ : IsLocallyConstant ψ)
    (hB : Continuous fun p : X × Y ↦ B p.1 p.2) {φ : X → V} (hφ : IsLocallyConstant φ)
    (hK : HasCompactSupport φ) :
    φ ∈ (B.schroedinger ψ V).smoothVectors :=
  Representation.mem_smoothVectors_iff.mpr (isOpen_stabilizer_schroedinger hψ hB hφ hK)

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
    (isOpen_stabilizer_schroedinger (V := V) hψc hB hφ hK))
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
