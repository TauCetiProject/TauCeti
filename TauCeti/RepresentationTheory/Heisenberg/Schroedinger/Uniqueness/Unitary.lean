/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Continuous
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Analysis.Fourier.Pairing.DualCoordinates
import TauCeti.Analysis.HeisenbergModel.Fock.SegalBargmann
import TauCeti.Analysis.HeisenbergModel.Multiplicity
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Haar
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.RepresentationTheory.Continuous.Unitary.StronglyContinuous

/-!
# Unitary Stone–von Neumann for real Heisenberg groups

For a perfect pairing of finite-dimensional real vector spaces, a nontrivial continuous
unitary central character determines the irreducible strongly continuous unitary
representation up to unitary equivalence. Every such representation without the
irreducibility condition is a Hilbert sum of copies of the Schrödinger model.

We use the coefficient-first half-alternating extension and give the intertwining law
on almost-everywhere representatives for any additive Haar measure. In the coordinates
of `TauCeti.Fock.realLagrangian`, the modulation is `exp (-2i ⟪u,t⟫)`. Matching this with
the prescribed character determines the dual coordinates, including the sign of the
half-phase. The comparison `TauCeti.Fock.schroedingerEquiv` then identifies the model
with the completed Gaussian reproducing space.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), I.§10.
* P. Garrett, *Stone–von Neumann theorem* (2020), Claims 0.1–0.7.
* S. Kudla, *Notes on the local theta correspondence* (1996), I.2, Lemma 2.2.
-/

public noncomputable section

open Complex MeasureTheory Multiplicative TauCeti TauCeti.Fock
open scoped InnerProductSpace

attribute [local instance] trivialMulDistribMulAction

universe u

namespace LinearMap

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ι : Type*} [Fintype ι]
  (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (ψ : AddChar ℝ ℂ)
  (d : X ≃L[ℝ] EuclideanSpace ℝ ι) (r : Y ≃L[ℝ] EuclideanSpace ℝ ι)

variable (hr : ∀ x y, ψ (B x y / 2) = exp (-(I * (⟪d x, r y⟫_ℝ : ℂ))))

include hr in
private theorem phase_eq_sum (x : X) (y : Y) :
    ψ (B x y / 2) = exp (-(I * ∑ i, ((d x).ofLp i : ℂ) * (r y).ofLp i)) := by
  rw [hr, real_inner_comm]
  simp [PiLp.inner_apply, RCLike.inner_apply]

include hr in
private theorem datum_coordinates [DecidableEq ι] (v w : X × Y) :
    heisenbergDatum 1 ((realLagrangian 1).equiv (d v.1, r v.2))
        ((realLagrangian 1).equiv (d w.1, r w.2)) =
      ψ ((⅟(2 : ℝ) • (B.polarizedForm - B.polarizedForm.flip)) v w) := by
  have h : (⅟(2 : ℝ) • (B.polarizedForm - B.polarizedForm.flip)) v w =
      B v.1 w.2 / 2 - B w.1 v.2 / 2 := by
    simp [invOf_eq_inv]
    ring
  rw [h, ψ.map_sub_eq_div, heisenbergDatum_realLagrangian_equiv]
  simp [phase_eq_sum B ψ d r hr, ← Complex.exp_sub, Finset.sum_sub_distrib]
  congr 1
  ring

variable [DecidableEq ι] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]

include hr in
private theorem exists_schroedinger_coordinates :
    ∃ A : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) ≃ₗᵢ[ℂ] Lp ℂ 2 μ,
      ∀ x y f, A (schroedingerRep 1 ((realLagrangian 1).equiv (d x, r y)) f) =ᵐ[μ] fun u ↦
        ψ (B u y + B x y / 2) * A f (u + x) := by
  have : FiniteDimensional ℝ X := d.symm.toLinearEquiv.finiteDimensional
  obtain ⟨A, hA⟩ := d.toContinuousAddEquiv.exists_lpEquiv_of_isAddHaarMeasure
    (E := ℂ) μ volume 2 ℂ
  refine ⟨A, fun x y f ↦ ?_⟩
  have hq : QuasiMeasurePreserving d μ volume :=
    d.toContinuousAddEquiv.quasiMeasurePreserving_addHaar μ volume
  have hf := hq.ae (coeFn_schroedingerRep 1 (d x) (r y) f)
  filter_upwards [hA (schroedingerRep 1 ((realLagrangian 1).equiv (d x, r y)) f), hf,
    (measurePreserving_add_right μ x).quasiMeasurePreserving.ae (hA f)] with u h₁ h₂ h₃
  have hu : ψ (B u y) = exp (-(2 * I * ∑ i, ((d u).ofLp i : ℂ) * (r y).ofLp i)) := by
    rw [← add_halves (B u y), ψ.map_add_eq_mul, phase_eq_sum B ψ d r hr, ← Complex.exp_add]
    congr 1
    ring
  rw [h₁, h₃, ψ.map_add_eq_mul, hu, phase_eq_sum B ψ d r hr]
  simp [h₂, Complex.real_smul]
  ring

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (ρ : ContRepresentation ℂ
    (⅟(2 : ℝ) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet.Extension H)
  (hcont : ∀ v : H, Continuous fun g ↦ ρ g v)
  (hiso : ∀ g (v : H), ‖ρ g v‖ = ‖v‖)
  (hcentral : ∀ (t : ℝ) (v : H), ρ (FactorSet.inl _ (ofAdd t)) v = ψ t • v)

omit [MeasurableSpace X] [BorelSpace X] in
include hcont hiso hcentral in
private theorem exists_section_representation
    (P : (X × Y) ≃ₜ+ (ι → ℂ))
    (hP : ∀ v w, heisenbergDatum 1 (P v) (P w) =
      ψ ((⅟(2 : ℝ) • (B.polarizedForm - B.polarizedForm.flip)) v w)) :
    ∃ τ : (heisenbergDatum (1 : ι → ℤˣ)).Representation H,
      ∀ g v, ρ g v = ψ g.left.toAdd • τ (P g.right.toAdd) v := by
  let α := (⅟(2 : ℝ) • (B.polarizedForm - B.polarizedForm.flip)).bilinearFactorSet
  let s := fun z ↦ α.canonicalSection (ofAdd (P.symm z))
  have hs : Continuous s := (FactorSet.continuous_canonicalSection α).comp
    (continuous_ofAdd.comp P.symm.continuous)
  have hmul (x y : ι → ℂ) (v : H) :
      ρ (s x) (ρ (s y) v) = heisenbergDatum 1 x y • ρ (s (x + y)) v := by
    dsimp only [s]
    rw [ρ.apply_apply, FactorSet.canonicalSection_mul, ← ρ.apply_apply]
    rw [BilinMap.bilinearFactorSet_apply, hcentral, ← hP]
    simp
  have hρ := (ContRepresentation.isUnitary_iff_norm_map ρ).2 hiso
  have hc : Continuous fun q : (ι → ℂ) × H ↦ ρ (s q.1) q.2 :=
    (hρ.continuous_apply_prod hcont).comp ((hs.comp continuous_fst).prodMk continuous_snd)
  refine ⟨⟨fun z ↦ ρ (s z), hmul, fun z ↦ hiso _, hc⟩, fun g v ↦ ?_⟩
  have hg := congrArg ρ (α.inl_mul_canonicalSection g)
  rw [map_mul] at hg
  rw [← hg, mul_apply_eq_comp]
  simpa [s] using hcentral g.left.toAdd (ρ (α.canonicalSection g.right) v)

open ReproducingModel

variable (hB : Function.Bijective B.flip)
  (hψ : Continuous ψ) (hunit : ∀ t, ‖ψ t‖ = 1) (hne : ψ ≠ 1)

include hB hψ hunit hne hcont hiso hcentral in
include d in
private theorem exists_unitary_models :
    ∃ (P : (X × Y) ≃ₜ+ (ι → ℂ))
      (τ : (heisenbergDatum (1 : ι → ℤˣ)).Representation H)
      (σ : (heisenbergDatum (1 : ι → ℤˣ)).Representation (Lp ℂ 2 μ))
      (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] HilbertCompletion (heisenbergDatum 1) (measure ι) (gaussian ι)),
      (∀ z f, hilbertHeisenbergRep _ _ _ z (U f) = U (σ z f)) ∧
      (∀ g v, ρ g v = ψ g.left.toAdd • τ (P g.right.toAdd) v) ∧
      ∀ t (x : X) (y : Y) f, ⇑(ψ t • σ (P (x, y)) f) =ᵐ[μ] fun u ↦
        ψ (t + B u y + B x y / 2) * f (u + x) := by
  obtain ⟨r, hr⟩ := exists_dual_coordinates B ψ d hB hψ hunit hne
  let P := (d.prodCongr r).toContinuousAddEquiv.trans (realLagrangian 1).equiv
  obtain ⟨τ, hτ⟩ := exists_section_representation B ψ ρ hcont hiso hcentral P
    (datum_coordinates B ψ d r hr)
  obtain ⟨A, hA⟩ := exists_schroedinger_coordinates B ψ d r hr μ
  refine ⟨P, τ, (schroedingerRep 1).conj A, A.symm.trans (schroedingerEquiv 1),
    fun z f ↦ ?_, hτ, fun t x y f ↦ ?_⟩
  · simp [HeisenbergDatum.Representation.conj_apply]
  · rw [HeisenbergDatum.Representation.conj_apply]
    have hp : P (x, y) = (realLagrangian 1).equiv (d x, r y) := by simp [P]
    rw [hp]
    filter_upwards [Lp.coeFn_smul (ψ t)
      (A (schroedingerRep 1 ((realLagrangian 1).equiv (d x, r y)) (A.symm f))),
      hA x y (A.symm f)] with u h₁ h₂
    simp only [h₁, Pi.smul_apply, smul_eq_mul, h₂, A.apply_symm_apply, ψ.map_add_eq_mul,
      mul_assoc]

variable [FiniteDimensional ℝ X] [CompleteSpace H]

include hB hψ hunit hne hcont hiso hcentral in
/-- **Unitary Stone–von Neumann with Hilbert multiplicities.** For a perfect real pairing
and nontrivial continuous unitary central character, every strongly continuous unitary
representation is a Hilbert sum of the Schrödinger model. In each component the action
is translation by `x` with phase `ψ (t + B u y + B x y / 2)`. -/
theorem exists_equiv_lp_schroedinger :
    ∃ (I : Type u) (T : H ≃ₗᵢ[ℂ] lp (fun _ : I ↦ Lp ℂ 2 μ) 2),
      ∀ g v i, T (ρ g v) i =ᵐ[μ] fun u ↦
        ψ (g.left.toAdd + B u g.right.toAdd.2 + B g.right.toAdd.1 g.right.toAdd.2 / 2) *
          T v i (u + g.right.toAdd.1) := by
  let n := Module.finrank ℝ X
  obtain ⟨P, τ, σ, U, hU, hτ, hσ⟩ :=
    exists_unitary_models B ψ (toEuclidean (E := X)) μ ρ hcont hiso hcentral hB hψ hunit hne
  obtain ⟨I, T, hT⟩ := τ.exists_equiv_lp (MeasurableEquiv.toLp 2 (Fin n → ℂ))
    (fun t ↦ ⟨_, heisenbergDatum_sq_eq_exp_inner_mul_I 1 t⟩) U σ hU
  refine ⟨I, T, fun g v i ↦ ?_⟩
  rw [hτ, map_smul, FunLike.coe_smul, Pi.smul_apply, hT]
  exact hσ _ _ _ _

include hB hne hcont hiso hcentral in
/-- **Unitary Stone–von Neumann.** An irreducible strongly continuous unitary representation
with nontrivial central character is unitarily equivalent to the
Schrödinger model. Irreducibility here concerns closed invariant subspaces. -/
theorem exists_equiv_schroedinger_of_irreducible [Nontrivial H]
    (hirr : ∀ S : Submodule ℂ H, IsClosed (S : Set H) →
      (∀ g v, v ∈ S → ρ g v ∈ S) → S = ⊥ ∨ S = ⊤) :
    ∃ T : H ≃ₗᵢ[ℂ] Lp ℂ 2 μ,
      ∀ g v, T (ρ g v) =ᵐ[μ] fun u ↦
        ψ (g.left.toAdd + B u g.right.toAdd.2 + B g.right.toAdd.1 g.right.toAdd.2 / 2) *
          T v (u + g.right.toAdd.1) := by
  obtain ⟨v, hv⟩ := exists_norm_eq H zero_le_one
  have hψ : Continuous ψ := by
    have hc := (hcont v).comp ((FactorSet.continuous_inl _).comp continuous_ofAdd)
    refine ((continuous_const (y := v)).inner (𝕜 := ℂ) hc).congr fun t ↦ ?_
    simp [Function.comp_def, hcentral, inner_smul_right, hv]
  have hunit (t : ℝ) : ‖ψ t‖ = 1 := by
    simpa [hcentral, norm_smul, hv] using hiso (FactorSet.inl _ (ofAdd t)) v
  let n := Module.finrank ℝ X
  obtain ⟨P, τ, σ, U, hU, hτ, hσ⟩ :=
    exists_unitary_models B ψ (toEuclidean (E := X)) μ ρ hcont hiso hcentral hB hψ hunit hne
  have ht : ∀ S : Submodule ℂ H, IsClosed (S : Set H) →
      (∀ z v, v ∈ S → τ z v ∈ S) → S = ⊥ ∨ S = ⊤ := by
    refine fun S hS h ↦ hirr S hS fun g v hv ↦ ?_
    rw [hτ]
    exact S.smul_mem _ (h _ _ hv)
  obtain ⟨T, hT⟩ := τ.exists_equiv_of_irreducible (MeasurableEquiv.toLp 2 (Fin n → ℂ))
    (fun t ↦ ⟨_, heisenbergDatum_sq_eq_exp_inner_mul_I 1 t⟩) U σ hU ht
  refine ⟨T, fun g v ↦ ?_⟩
  rw [hτ, map_smul, hT]
  exact hσ _ _ _ _

end LinearMap
