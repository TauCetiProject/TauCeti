/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic
public import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# The tensor bicentralizer in the faithful range

When the tensor degree is at most the dimension, the image of the place-permutation
action on tensor space equals its double centralizer over every commutative semiring.
In particular, no invertibility assumption on the factorial is needed.

A basis word with distinct letters is cyclic for the centralizer: diagonal tensor
operators already send it to every basis word. The projection onto its permutation
orbit also belongs to the centralizer. A bicentralizing endomorphism therefore takes
this cyclic vector into its group-algebra orbit and is determined by that value.
This supplies the reverse commutant once the Schur algebra is identified with the
centralizer of place permutations.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, §2 and §6.
* D. Benson and S. Doty, *Schur–Weyl duality over finite fields*, §3.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {R : Type*} [CommSemiring R] {n d : ℕ}

private noncomputable def wordOrbitProjection (w : Fin d → Fin n) :
    Module.End R (⨂[R] _ : Fin d, Fin n → R) := by
  classical
  exact (tensorPowerBasis R n d).constr R fun J =>
    if ∃ σ : Equiv.Perm (Fin d), (fun i => w (σ.symm i)) = J
    then tensorPowerBasis R n d J else 0

private theorem wordOrbitProjection_basis (w J : Fin d → Fin n) :
    wordOrbitProjection (R := R) w (tensorPowerBasis R n d J) =
      if ∃ σ : Equiv.Perm (Fin d), (fun i => w (σ.symm i)) = J
      then tensorPowerBasis R n d J else 0 := by
  classical
  simp only [wordOrbitProjection, Module.Basis.constr_basis]

private theorem wordOrbitProjection_commute (w : Fin d → Fin n)
    (τ : Equiv.Perm (Fin d)) :
    Commute (wordOrbitProjection (R := R) w) (permTensorAction R n d τ) := by
  classical
  have horbit (J : Fin d → Fin n) :
      (∃ σ : Equiv.Perm (Fin d), (fun i => w (σ.symm i)) = fun i => J (τ.symm i)) ↔
        ∃ σ : Equiv.Perm (Fin d), (fun i => w (σ.symm i)) = J := by
    constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨τ⁻¹ * σ, funext fun i => ?_⟩
      have hσi := congrFun hσ (τ i)
      rw [Equiv.symm_apply_apply] at hσi
      simpa only [← Equiv.Perm.inv_def, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply,
        Equiv.Perm.coe_inv] using hσi
    · rintro ⟨σ, rfl⟩
      exact ⟨τ * σ, by
        simp only [← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.mul_apply]⟩
  apply (tensorPowerBasis R n d).ext
  intro J
  simp only [mul_apply_eq_comp, permTensorAction_tensorPowerBasis,
    wordOrbitProjection_basis, horbit]
  split <;> simp

private theorem wordOrbitProjection_mem_centralizer (w : Fin d → Fin n) :
    wordOrbitProjection (R := R) w ∈ Subalgebra.centralizer R
      ((permTensorActionAlgHom R n d).range : Set (Module.End R
        (⨂[R] _ : Fin d, Fin n → R))) := by
  rw [AlgHom.coe_range, permTensorActionAlgHom_def,
    Representation.mem_centralizer_range_asAlgebraHom_iff]
  exact wordOrbitProjection_commute w

private theorem wordOrbitProjection_apply_eq_action (w : Fin d → Fin n)
    (x : ⨂[R] _ : Fin d, Fin n → R) :
    ∃ a : MonoidAlgebra R (Equiv.Perm (Fin d)),
      permTensorActionAlgHom R n d a (tensorPowerBasis R n d w) =
        wordOrbitProjection w x := by
  classical
  let e := (LinearMap.applyₗ (R := R)
    (tensorPowerBasis R n d w)).comp (permTensorActionAlgHom R n d).toLinearMap
  suffices h : wordOrbitProjection w x ∈ LinearMap.range e from h
  rw [← (tensorPowerBasis R n d).sum_repr x, map_sum]
  apply Submodule.sum_mem
  intro J _
  rw [map_smul, wordOrbitProjection_basis]
  apply Submodule.smul_mem
  split
  · rename_i h
    obtain ⟨σ, rfl⟩ := h
    exact ⟨MonoidAlgebra.single σ 1, by simp [e]⟩
  · exact Submodule.zero_mem _

/-- In the faithful range the place-permutation image is its own bicentralizer, over any
commutative semiring. This computes the reverse commutant of the full permutation centralizer,
including in positive characteristic and over rings with zero divisors. -/
theorem centralizer_centralizer_range_permTensorActionAlgHom_of_le (h : d ≤ n) :
    Subalgebra.centralizer R
        (Subalgebra.centralizer R ((permTensorActionAlgHom R n d).range :
          Set (Module.End R (⨂[R] _ : Fin d, Fin n → R))) :
          Set (Module.End R (⨂[R] _ : Fin d, Fin n → R))) =
      (permTensorActionAlgHom R n d).range := by
  apply le_antisymm _ (Subalgebra.le_centralizer_centralizer R)
  intro b hb
  let w : Fin d → Fin n := Fin.castLE h
  have hw : Function.Injective w := Fin.castLE_injective h
  have hfix : wordOrbitProjection w (b (tensorPowerBasis R n d w)) =
      b (tensorPowerBasis R n d w) := by
    have hc := (Subalgebra.mem_centralizer_iff R).mp hb _
      (wordOrbitProjection_mem_centralizer w)
    have hp : wordOrbitProjection (R := R) w (tensorPowerBasis R n d w) =
        tensorPowerBasis R n d w := by
      rw [wordOrbitProjection_basis, ite_eq_left ⟨1, rfl⟩]
    simpa only [mul_apply_eq_comp, hp] using
      congrArg (fun f : Module.End R (⨂[R] _ : Fin d, Fin n → R) =>
        f (tensorPowerBasis R n d w)) hc
  obtain ⟨a, ha⟩ := wordOrbitProjection_apply_eq_action w (b (tensorPowerBasis R n d w))
  rw [hfix] at ha
  refine (AlgHom.mem_range _).mpr ⟨a, (tensorPowerBasis R n d).ext fun J => ?_⟩
  obtain ⟨f, hf⟩ := exists_map_tensorPowerBasis_eq R n d hw J
  have hfmem : PiTensorProduct.map (fun _ : Fin d => f) ∈ Subalgebra.centralizer R
      ((permTensorActionAlgHom R n d).range :
        Set (Module.End R (⨂[R] _ : Fin d, Fin n → R))) := by
    rw [AlgHom.coe_range, permTensorActionAlgHom_def,
      Representation.mem_centralizer_range_asAlgebraHom_iff]
    intro σ
    rw [permTensorAction_def]
    exact (PiTensorProduct.commute_reindexRepresentation_map R (Fin n → R) (Fin d) σ f).symm
  have hbcomm := ((Subalgebra.mem_centralizer_iff R).mp hb _ hfmem).symm
  have hacomm := PiTensorProduct.commute_reindexRepresentation_asAlgebraHom_map
    R (Fin n → R) (Fin d) a f
  rw [← permTensorAction_def, ← permTensorActionAlgHom_def] at hacomm
  have hacomm_apply := DFunLike.congr_fun hacomm.eq (tensorPowerBasis R n d w)
  have hbcomm_apply := DFunLike.congr_fun hbcomm (tensorPowerBasis R n d w)
  simp only [mul_apply_eq_comp] at hacomm_apply hbcomm_apply
  rw [← hf, hacomm_apply, ha, ← hbcomm_apply]

end TauCeti
